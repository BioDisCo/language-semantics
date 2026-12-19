//! Lower finite Rust loops to typed let-bindings and folds. The target IR has
//! no raw Lean syntax. Only named interface operations and fixed primitives
//! can occur as constants.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{json, Value};
use syn::{BinOp, Block, Expr, FnArg, ImplItem, Item, Member, Pat, Path, Signature, Stmt, Type};

use crate::path;
use crate::{attributes, type_name, Result};

type Term = Value;

fn var(name: &str) -> Term {
    json!({"var":{"name":name}})
}
fn builtin(name: &str) -> Term {
    json!({"builtin":{"name":name}})
}
fn interface(name: &str) -> Term {
    json!({"external":{"name":name}})
}
fn app(f: Term, x: Term) -> Term {
    json!({"app":{"f":f,"x":x}})
}
fn apps(f: Term, xs: impl IntoIterator<Item = Term>) -> Term {
    xs.into_iter().fold(f, app)
}
fn bind(name: &str, value: Term, body: Term) -> Term {
    json!({"letE":{"name":name,"value":value,"body":body}})
}
fn lam(name: &str, body: Term) -> Term {
    json!({"lam":{"name":name,"body":body}})
}
fn pair(x: Term, y: Term) -> Term {
    apps(builtin("pair"), [x, y])
}

#[derive(Clone, Default)]
struct Scope {
    locals: BTreeSet<String>,
    mutable: Vec<String>,
    hasher: Option<String>,
    inside_loop: bool,
    break_state: Option<Term>,
    continue_state: Option<Term>,
    // An entry borrow denotes a slot in an owned local map. Rust's borrow
    // checker rules out removing that slot before its final dereference.
    slots: BTreeMap<String, (String, Term, Term)>,
}

impl Scope {
    fn declare(&mut self, name: &str, mutable: bool) -> Result<()> {
        if !self.locals.insert(name.into()) {
            return Err(format!("shadowed loop local {name}"));
        }
        if mutable {
            self.mutable.push(name.into());
        }
        Ok(())
    }

    fn local(&self, x: &Expr) -> Result<String> {
        if let Expr::Path(p) = x {
            attributes(&p.attrs)?;
            if p.qself.is_none() {
                let name = path(&p.path)?;
                if self.locals.contains(&name) {
                    return Ok(name);
                }
            }
        }
        Err("expected a bound local".into())
    }

    fn mutable(&self, x: &Expr) -> Result<String> {
        let name = self.local(x)?;
        if self.mutable.contains(&name) {
            Ok(name)
        } else {
            Err("expected a mutable local".into())
        }
    }
}

#[derive(Default)]
struct HasBreak(bool);

impl<'ast> syn::visit::Visit<'ast> for HasBreak {
    fn visit_expr_break(&mut self, _: &'ast syn::ExprBreak) {
        self.0 = true;
    }
    fn visit_expr_for_loop(&mut self, _: &'ast syn::ExprForLoop) {}
    fn visit_expr_while(&mut self, _: &'ast syn::ExprWhile) {}
    fn visit_expr_loop(&mut self, _: &'ast syn::ExprLoop) {}
    fn visit_expr_closure(&mut self, _: &'ast syn::ExprClosure) {}
    fn visit_item(&mut self, _: &'ast syn::Item) {}
}

fn tuple(items: &[Term]) -> Term {
    match items {
        [] => builtin("unit"),
        [x] => x.clone(),
        [x, rest @ ..] => pair(x.clone(), tuple(rest)),
    }
}

fn unpack(names: &[String], value: Term, body: Term) -> Term {
    match names {
        [] => body,
        [name] => bind(name, value, body),
        [name, rest @ ..] => bind(
            name,
            app(builtin("fst"), value.clone()),
            unpack(rest, app(builtin("snd"), value), body),
        ),
    }
}

fn pattern(p: &Pat, scope: &mut Scope, allow_mut: bool) -> Result<Vec<String>> {
    match p {
        Pat::Ident(i)
            if i.attrs.is_empty()
                && (i.by_ref.is_none() || i.mutability.is_none())
                && i.subpat.is_none()
                && (allow_mut || i.mutability.is_none()) =>
        {
            let name = i.ident.to_string();
            scope.declare(&name, i.mutability.is_some())?;
            Ok(vec![name])
        }
        Pat::Type(t) if t.attrs.is_empty() => pattern(&t.pat, scope, allow_mut),
        Pat::Wild(w) if w.attrs.is_empty() => Ok(vec!["_".into()]),
        Pat::Reference(r) if r.attrs.is_empty() && r.mutability.is_none() => {
            pattern(&r.pat, scope, false)
        }
        Pat::Tuple(t) if t.attrs.is_empty() && t.elems.len() >= 2 => {
            let mut vars = Vec::new();
            for p in &t.elems {
                let names = pattern(p, scope, allow_mut)?;
                if names.len() != 1 {
                    return Err("nested tuple binding".into());
                }
                vars.extend(names);
            }
            Ok(vars)
        }
        _ => Err("unsupported loop pattern".into()),
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Returns {
    Value,
    Result,
    Option,
}

impl Returns {
    fn of(sig: &Signature) -> Self {
        let syn::ReturnType::Type(_, ty) = &sig.output else {
            return Self::Value;
        };
        let Type::Path(ty) = ty.as_ref() else {
            return Self::Value;
        };
        match ty
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .as_deref()
        {
            Some("Option") => Self::Option,
            Some(name) if name.ends_with("Result") => Self::Result,
            _ => Self::Value,
        }
    }

    fn bind(self) -> Result<Term> {
        match self {
            Self::Option => Ok(builtin("bindOption")),
            Self::Result => Ok(builtin("bindResult")),
            Self::Value => Err("question mark outside a supported Option or Result".into()),
        }
    }

    fn success(self, value: Term) -> Term {
        match self {
            Self::Result => app(builtin("ok"), value),
            Self::Option => app(builtin("some"), value),
            Self::Value => value,
        }
    }
}

struct Lower<'a> {
    owner: &'a str,
    function_items: &'a BTreeSet<String>,
    sizes: &'a BTreeMap<String, u64>,
    returns: Returns,
    receiver_effects: Option<&'a BTreeSet<String>>,
}

impl Lower<'_> {
    fn receiver_call(&self, x: &Expr, scope: &Scope) -> Result<Option<Term>> {
        let Expr::MethodCall(m) = x else {
            return Ok(None);
        };
        let Some(methods) = self.receiver_effects else {
            return Ok(None);
        };
        let method = m.method.to_string();
        if !matches!(m.receiver.as_ref(), Expr::Path(p) if p.path.is_ident("self"))
            || !methods.contains(&method)
        {
            return Ok(None);
        }
        attributes(&m.attrs)?;
        if m.turbofish.is_some() {
            return Err("unsupported receiver call type arguments".into());
        }
        let mut args = vec![var("self")];
        for a in &m.args {
            args.push(self.expr(a, scope)?);
        }
        Ok(Some(apps(interface(&format!("method_{method}")), args)))
    }

    // A discarded return value can still change a mutable local. Separate the
    // transition from any result adapter so the receiver is updated exactly once.
    fn local_action(&self, x: &Expr, scope: &Scope) -> Result<Option<(String, Term)>> {
        let Expr::MethodCall(m) = x else {
            return Ok(None);
        };
        let Ok(local) = scope.mutable(&m.receiver) else {
            return Ok(None);
        };
        attributes(&m.attrs)?;
        if m.turbofish.is_some() {
            return Err("unsupported type arguments on a mutable local action".into());
        }
        let mut args = vec![var(&local)];
        for a in &m.args {
            args.push(self.expr(a, scope)?);
        }
        let effect = apps(interface(&format!("transition_{}", m.method)), args);
        Ok(Some((local, effect)))
    }

    fn discarded_try(&self, x: &Expr, scope: &Scope, after: Term) -> Result<Term> {
        if self.receiver_effects.is_none() && self.returns == Returns::Result {
            let (action, adapter) = match x {
                Expr::MethodCall(m)
                    if m.args.is_empty()
                        && m.turbofish.is_none()
                        && matches!(m.receiver.as_ref(), Expr::MethodCall(_)) =>
                {
                    attributes(&m.attrs)?;
                    (m.receiver.as_ref(), Some(&m.method))
                }
                _ => (x, None),
            };
            if let Some((local, effect)) = self.local_action(action, scope)? {
                let mut value = app(builtin("fst"), var("#effect"));
                if let Some(method) = adapter {
                    value = app(interface(&format!("method_{method}")), value);
                }
                let tail = apps(self.returns.bind()?, [value, lam("#unused", after)]);
                return Ok(bind(
                    "#effect",
                    effect,
                    bind(&local, app(builtin("snd"), var("#effect")), tail),
                ));
            }
        }
        self.result_bind(x, scope, "#unused", after)
    }

    // Chained calls such as obj.read()?.extract()? propagate the first error
    // before evaluating arguments to the next method.
    fn fallible(&self, x: &Expr, scope: &Scope) -> Result<Term> {
        if let Expr::MethodCall(m) = x {
            if let Expr::Try(t) = &*m.receiver {
                if m.turbofish.is_some() || self.receiver_effects.is_some() {
                    return Err("unsupported stateful or generic try chain".into());
                }
                attributes(&m.attrs)?;
                attributes(&t.attrs)?;
                let mut args = vec![var("#receiver")];
                for a in &m.args {
                    args.push(self.expr(a, scope)?);
                }
                let call = apps(interface(&format!("method_{}", m.method)), args);
                return Ok(apps(
                    self.returns.bind()?,
                    [self.fallible(&t.expr, scope)?, lam("#receiver", call)],
                ));
            }
        }
        self.expr(x, scope)
    }

    fn result_bind(&self, x: &Expr, scope: &Scope, name: &str, body: Term) -> Result<Term> {
        if self.receiver_effects.is_some() {
            if self.returns != Returns::Result {
                return Err("expected Result in a receiver computation".into());
            }
            let effect = match self.receiver_call(x, scope)? {
                Some(effect) => effect,
                None => pair(self.expr(x, scope)?, var("self")),
            };
            return Ok(apps(
                builtin("bindStateResult"),
                [effect, lam(name, lam("self", body))],
            ));
        }
        Ok(apps(
            self.returns.bind()?,
            [self.fallible(x, scope)?, lam(name, body)],
        ))
    }

    // Let the selected branch produce an Option or Result, then bind the
    // continuation once, outside the lexical scope of its local bindings.
    fn branch_result(&self, x: &Expr, scope: &Scope) -> Result<Term> {
        match x {
            Expr::Try(t) => {
                attributes(&t.attrs)?;
                self.fallible(&t.expr, scope)
            }
            Expr::If(i) => {
                attributes(&i.attrs)?;
                let (_, other) = i.else_branch.as_ref().ok_or("value if needs an else")?;
                let no = self.branch_result(other, scope)?;
                if let Expr::Let(cond) = i.cond.as_ref() {
                    attributes(&cond.attrs)?;
                    let mut local = scope.clone();
                    let branch = self.match_pattern(&cond.pat, &mut local)?;
                    let yes = self.block_result(&i.then_branch, &local)?;
                    return Ok(json!({"caseE":{
                        "value": self.expr(&cond.expr, scope)?,
                        "arms": [[branch, yes], ["wildcard", no]]
                    }}));
                }
                let yes = self.block_result(&i.then_branch, scope)?;
                Ok(json!({"ite":{"test":self.expr(&i.cond,scope)?,"yes":yes,"no":no}}))
            }
            Expr::Block(b) if b.label.is_none() => {
                attributes(&b.attrs)?;
                self.block_result(&b.block, scope)
            }
            _ => Ok(self.returns.success(self.expr(x, scope)?)),
        }
    }

    fn block_result(&self, block: &Block, scope: &Scope) -> Result<Term> {
        let Some((Stmt::Expr(tail, None), stmts)) = block.stmts.split_last() else {
            return Err("expected block value".into());
        };
        if !stmts.iter().all(|s| matches!(s, Stmt::Local(_))) {
            return Err("value blocks support only local bindings".into());
        }
        let mut local = scope.clone();
        local.mutable.clear();
        self.statements(stmts, &local, &|s| self.branch_result(tail, s))
    }

    fn field_mutation(
        &self,
        m: &syn::ExprMethodCall,
        scope: &Scope,
    ) -> Result<Option<(String, Term)>> {
        let (target, entry_key) = if m.method == "or_insert_with" {
            let Expr::MethodCall(entry) = m.receiver.as_ref() else {
                return Err("expected map entry".into());
            };
            attributes(&entry.attrs)?;
            if entry.method != "entry"
                || entry.turbofish.is_some()
                || entry.args.len() != 1
                || m.args.len() != 1
                || !matches!(&m.args[0], Expr::Closure(c) if c.inputs.is_empty())
            {
                return Err("expected entry(key).or_insert_with(|| value)".into());
            }
            (&entry.receiver, Some(&entry.args[0]))
        } else {
            (&m.receiver, None)
        };
        let Expr::Field(field) = target.as_ref() else {
            return Ok(None);
        };
        if entry_key.is_none()
            && !matches!(
                m.method.to_string().as_str(),
                "insert" | "shift_remove" | "clear" | "extend"
            )
        {
            return Ok(None);
        }
        let owner = if self.receiver_effects.is_some() && scope.local(&field.base)? == "self" {
            "self".to_owned()
        } else {
            scope.mutable(&field.base)?
        };
        attributes(&field.attrs)?;
        let Member::Named(name) = &field.member else {
            return Err("expected named mutable field".into());
        };
        let old = app(interface(&format!("field_{name}")), var(&owner));
        let new = match (m.method.to_string().as_str(), m.args.len()) {
            ("or_insert_with", 1) => apps(
                builtin("ensure"),
                [
                    old,
                    self.expr(entry_key.ok_or("expected entry key")?, scope)?,
                    app(self.expr(&m.args[0], scope)?, builtin("unit")),
                ],
            ),
            ("insert", 2) => apps(
                builtin("insert"),
                [
                    old,
                    self.expr(&m.args[0], scope)?,
                    self.expr(&m.args[1], scope)?,
                ],
            ),
            ("shift_remove", 1) => apps(builtin("erase"), [old, self.expr(&m.args[0], scope)?]),
            ("clear", 0) => builtin("nil"),
            ("extend", 1) => apps(builtin("append"), [old, self.expr(&m.args[0], scope)?]),
            _ => return Err("unsupported receiver field mutation".into()),
        };
        Ok(Some((
            owner.clone(),
            apps(interface(&format!("set_{name}")), [var(&owner), new]),
        )))
    }

    fn variant(&self, p: &Path) -> Result<Term> {
        let n = path(p)?;
        match n.as_str() {
            "Some" | "Option::Some" => return Ok(builtin("some")),
            "None" | "Option::None" => return Ok(builtin("none")),
            "Ok" | "Result::Ok" => return Ok(builtin("ok")),
            "Err" | "Result::Err" => return Ok(builtin("err")),
            _ => {}
        }
        if !n.contains("::") {
            return Err("expected a qualified variant".into());
        }
        let name = n
            .strip_prefix("Self::")
            .map(|v| format!("{}::{v}", self.owner))
            .unwrap_or(n);
        Ok(interface(&format!("variant_{}", name.replace("::", "_"))))
    }

    fn match_pattern(&self, p: &Pat, scope: &mut Scope) -> Result<Term> {
        match p {
            Pat::Reference(r) if r.attrs.is_empty() && r.mutability.is_none() => {
                self.match_pattern(&r.pat, scope)
            }
            Pat::Wild(w) if w.attrs.is_empty() => Ok(json!("wildcard")),
            Pat::Ident(i) if i.attrs.is_empty() && i.mutability.is_none() && i.subpat.is_none() => {
                let name = i.ident.to_string();
                if name == "None" {
                    return Ok(builtin("none"));
                }
                if name.starts_with(char::is_uppercase) {
                    return Err("unqualified constant or variant in match pattern".into());
                }
                scope.declare(&name, false)?;
                Ok(var(&name))
            }
            Pat::Lit(l) if l.attrs.is_empty() => self.expr(&Expr::Lit(l.clone()), scope),
            Pat::Tuple(p) if p.attrs.is_empty() => {
                let items = p
                    .elems
                    .iter()
                    .map(|item| self.match_pattern(item, scope))
                    .collect::<Result<Vec<_>>>()?;
                Ok(match items.as_slice() {
                    [item] => app(builtin("singletonTuple"), item.clone()),
                    _ => tuple(&items),
                })
            }
            Pat::Slice(p) if p.attrs.is_empty() => {
                let items = p
                    .elems
                    .iter()
                    .map(|item| self.match_pattern(item, scope))
                    .collect::<Result<Vec<_>>>()?;
                Ok(items.into_iter().rev().fold(builtin("nil"), |tail, item| {
                    apps(builtin("cons"), [item, tail])
                }))
            }
            Pat::Path(p) if p.attrs.is_empty() && p.qself.is_none() => self.variant(&p.path),
            Pat::Struct(p)
                if p.attrs.is_empty()
                    && p.qself.is_none()
                    && p.fields.is_empty()
                    && p.rest.as_ref().is_some_and(|r| r.attrs.is_empty()) =>
            {
                let tag = path(&p.path)?.replace("::", "_");
                Ok(interface(&format!("tag_{tag}")))
            }
            Pat::Struct(p) if p.attrs.is_empty() && p.qself.is_none() && p.rest.is_none() => {
                let name = path(&p.path)?;
                let path = name
                    .strip_prefix("Self::")
                    .map(|v| format!("{}::{v}", self.owner))
                    .unwrap_or(name);
                let mut ctor = format!("variant_{}", path.replace("::", "_"));
                let mut args = Vec::new();
                for f in &p.fields {
                    attributes(&f.attrs)?;
                    let Member::Named(name) = &f.member else {
                        return Err("expected named pattern field".into());
                    };
                    ctor.push('_');
                    ctor.push_str(&name.to_string());
                    args.push(self.match_pattern(&f.pat, scope)?);
                }
                Ok(apps(interface(&ctor), args))
            }
            Pat::TupleStruct(p) if p.attrs.is_empty() && p.qself.is_none() => {
                let args = p
                    .elems
                    .iter()
                    .map(|arg| self.match_pattern(arg, scope))
                    .collect::<Result<Vec<_>>>()?;
                Ok(apps(self.variant(&p.path)?, args))
            }
            _ => Err("unsupported enum pattern".into()),
        }
    }

    fn cases(
        &self,
        m: &syn::ExprMatch,
        scope: &Scope,
        body: &dyn Fn(&Expr, &Scope) -> Result<Term>,
    ) -> Result<Term> {
        attributes(&m.attrs)?;
        let guarded = m.arms.iter().any(|arm| arm.guard.is_some());
        if guarded
            && !m
                .arms
                .last()
                .is_some_and(|arm| arm.guard.is_none() && matches!(arm.pat, Pat::Wild(_)))
        {
            return Err("guarded matches require a final unguarded wildcard".into());
        }
        let mut arms = Vec::new();
        for arm in &m.arms {
            attributes(&arm.attrs)?;
            let patterns: Vec<&Pat> = match &arm.pat {
                Pat::Or(o) if o.attrs.is_empty() => o.cases.iter().collect(),
                p => vec![p],
            };
            for p in patterns {
                let mut local = scope.clone();
                let pat = self.match_pattern(p, &mut local)?;
                let guard = arm
                    .guard
                    .as_ref()
                    .map(|(_, g)| self.expr(g, &local))
                    .transpose()?;
                arms.push((pat, guard, body(&arm.body, &local)?));
            }
        }
        let value = self.expr(&m.expr, scope)?;
        if !guarded {
            let arms: Vec<_> = arms.into_iter().map(|(p, _, b)| (p, b)).collect();
            return Ok(json!({"caseE":{"value":value, "arms":arms}}));
        }
        let (_, _, mut tail) = arms.pop().ok_or("expected a fallback arm")?;
        for (pat, guard, yes) in arms.into_iter().rev() {
            // Close the remainder over its original scope before binding arm variables.
            let next = app(var("#otherwise"), builtin("unit"));
            let hit = match guard {
                Some(test) => json!({"ite":{"test":test,"yes":yes,"no":next}}),
                None => yes,
            };
            let branch = if pat == "wildcard" {
                hit
            } else if let Some(name) = pat.pointer("/var/name").and_then(Value::as_str) {
                bind(name, var("#subject"), hit)
            } else {
                json!({"caseE":{"value":var("#subject"),"arms":[[pat,hit],["wildcard",next]]}})
            };
            tail = bind("#otherwise", lam("#ignored", tail), branch);
        }
        Ok(bind("#subject", value, tail))
    }

    fn expr(&self, x: &Expr, scope: &Scope) -> Result<Term> {
        match x {
            Expr::Match(m) => self.cases(m, scope, &|b, s| self.expr(b, s)),
            Expr::Path(p) if p.path.segments.len() > 1 && p.qself.is_none() => {
                attributes(&p.attrs)?;
                self.variant(&p.path)
            }
            Expr::Path(p)
                if p.qself.is_none()
                    && p.path.is_ident("None")
                    && !scope.locals.contains("None") =>
            {
                attributes(&p.attrs)?;
                Ok(builtin("none"))
            }
            Expr::Path(p) => {
                attributes(&p.attrs)?;
                if p.qself.is_none() {
                    let name = path(&p.path)?;
                    if name.contains("::")
                        && name
                            .rsplit("::")
                            .next()
                            .is_some_and(|s| s.chars().all(|c| c.is_ascii_uppercase() || c == '_'))
                    {
                        return Ok(interface(&format!("const_{}", name.replace("::", "_"))));
                    }
                    if !scope.locals.contains(&name) && self.function_items.contains(&name) {
                        return Ok(interface(&format!("item_{name}")));
                    }
                    if !scope.locals.contains(&name) {
                        if let Some(size) = self.sizes.get(&name) {
                            return Ok(json!({"number":{"value":size}}));
                        }
                    }
                }
                let n = scope.local(x)?;
                if scope.slots.contains_key(&n) {
                    return Err("entry borrow must be dereferenced".into());
                }
                Ok(var(&n))
            }
            Expr::Reference(r)
                if r.mutability.is_none() || matches!(r.expr.as_ref(), Expr::Struct(_)) =>
            {
                attributes(&r.attrs)?;
                self.expr(&r.expr, scope)
            }
            Expr::Block(b) if b.label.is_none() => {
                attributes(&b.attrs)?;
                let Some((Stmt::Expr(tail, None), stmts)) = b.block.stmts.split_last() else {
                    return Err("expected block value".into());
                };
                if !stmts.iter().all(|s| matches!(s, Stmt::Local(_))) {
                    return Err("value blocks support only local bindings".into());
                }
                self.statements(stmts, scope, &|s| self.expr(tail, s))
            }
            Expr::If(i) => {
                attributes(&i.attrs)?;
                let yes = Expr::Block(syn::ExprBlock {
                    attrs: vec![],
                    label: None,
                    block: i.then_branch.clone(),
                });
                let (_, no) = i.else_branch.as_ref().ok_or("value if needs an else")?;
                Ok(
                    json!({"ite":{"test":self.expr(&i.cond,scope)?,"yes":self.expr(&yes,scope)?,"no":self.expr(no,scope)?}}),
                )
            }
            Expr::Paren(p) => {
                attributes(&p.attrs)?;
                self.expr(&p.expr, scope)
            }
            Expr::Field(f) => {
                attributes(&f.attrs)?;
                let field = match &f.member {
                    Member::Named(n) => n.to_string(),
                    Member::Unnamed(n) => n.index.to_string(),
                };
                Ok(app(
                    interface(&format!("field_{field}")),
                    self.expr(&f.base, scope)?,
                ))
            }
            Expr::Index(i) => {
                attributes(&i.attrs)?;
                if let Expr::Range(r) = i.index.as_ref() {
                    attributes(&r.attrs)?;
                    if !matches!(r.limits, syn::RangeLimits::HalfOpen(_)) {
                        return Err("unsupported inclusive slice".into());
                    }
                    let (operation, endpoint) = match (&r.start, &r.end) {
                        (Some(lo), Some(hi)) => {
                            return Ok(apps(
                                interface("slice_between"),
                                [
                                    self.expr(&i.expr, scope)?,
                                    self.expr(lo, scope)?,
                                    self.expr(hi, scope)?,
                                ],
                            ))
                        }
                        (Some(n), None) => ("slice_from", n),
                        (None, Some(n)) => ("slice_to", n),
                        _ => return Err("expected one open end of a slice".into()),
                    };
                    return Ok(apps(
                        interface(operation),
                        [self.expr(&i.expr, scope)?, self.expr(endpoint, scope)?],
                    ));
                }
                Ok(apps(
                    interface("index"),
                    [self.expr(&i.expr, scope)?, self.expr(&i.index, scope)?],
                ))
            }
            Expr::Closure(c)
                if c.asyncness.is_none()
                    && c.movability.is_none()
                    && c.capture.is_none()
                    && c.lifetimes.is_none()
                    && c.constness.is_none()
                    && matches!(c.output, syn::ReturnType::Default) =>
            {
                attributes(&c.attrs)?;
                let mut body_scope = scope.clone();
                let bindings = c
                    .inputs
                    .iter()
                    .map(|p| pattern(p, &mut body_scope, false))
                    .collect::<Result<Vec<_>>>()?;
                let mut body = self.expr(&c.body, &body_scope)?;
                if bindings.is_empty() {
                    return Ok(lam("#unit", body));
                }
                for (i, names) in bindings.iter().enumerate().rev() {
                    let binder = format!("#arg{i}");
                    body = lam(&binder, unpack(names, var(&binder), body));
                }
                Ok(body)
            }
            Expr::Unary(u) => {
                attributes(&u.attrs)?;
                match u.op {
                    syn::UnOp::Not(_) => Ok(app(builtin("not"), self.expr(&u.expr, scope)?)),
                    syn::UnOp::Neg(_) => Ok(app(builtin("neg"), self.expr(&u.expr, scope)?)),
                    syn::UnOp::Deref(_) => {
                        let n = scope.local(&u.expr)?;
                        match scope.slots.get(&n) {
                            Some((map, k, d)) => {
                                Ok(apps(builtin("getD"), [var(map), k.clone(), d.clone()]))
                            }
                            None => Ok(app(interface("deref"), var(&n))),
                        }
                    }
                    _ => Err("unsupported unary loop operator".into()),
                }
            }
            Expr::Cast(c) => {
                attributes(&c.attrs)?;
                let cast = match type_name(&c.ty).as_deref() {
                    Some("i32") => "cast_i32",
                    Some("i64") => "cast_i64",
                    Some("u64") => "cast_u64",
                    Some("isize") => "cast_isize",
                    Some("f64") => "cast_f64",
                    _ => return Err("unsupported cast target in loop".into()),
                };
                Ok(app(interface(cast), self.expr(&c.expr, scope)?))
            }
            Expr::Binary(b) if matches!(b.op, BinOp::Rem(_)) => {
                attributes(&b.attrs)?;
                Ok(apps(
                    interface("remainder"),
                    [self.expr(&b.left, scope)?, self.expr(&b.right, scope)?],
                ))
            }
            Expr::Binary(b) if matches!(b.op, BinOp::Shl(_)) => {
                attributes(&b.attrs)?;
                Ok(apps(
                    interface("shift_left"),
                    [self.expr(&b.left, scope)?, self.expr(&b.right, scope)?],
                ))
            }
            Expr::Binary(b) => {
                attributes(&b.attrs)?;
                if matches!(b.op, BinOp::And(_) | BinOp::Or(_)) {
                    let l = self.expr(&b.left, scope)?;
                    let r = self.expr(&b.right, scope)?;
                    let (yes, no) = if matches!(b.op, BinOp::And(_)) {
                        (r, builtin("falsehood"))
                    } else {
                        (builtin("truth"), r)
                    };
                    return Ok(json!({"ite":{"test":l,"yes":yes,"no":no}}));
                }
                let op = match b.op {
                    BinOp::Add(_) => "add",
                    BinOp::Sub(_) => "sub",
                    BinOp::Mul(_) => "mul",
                    BinOp::Div(_) => "div",
                    BinOp::Lt(_) => "lt",
                    BinOp::Gt(_) => "gt",
                    BinOp::Le(_) => "le",
                    BinOp::Ge(_) => "ge",
                    BinOp::Eq(_) => "eq",
                    BinOp::Ne(_) => "ne",
                    _ => return Err("unsupported binary loop operator".into()),
                };
                Ok(apps(
                    builtin(op),
                    [self.expr(&b.left, scope)?, self.expr(&b.right, scope)?],
                ))
            }
            Expr::Lit(l) => {
                attributes(&l.attrs)?;
                if let syn::Lit::Bool(b) = &l.lit {
                    return Ok(builtin(if b.value { "truth" } else { "falsehood" }));
                }
                if let syn::Lit::Byte(b) = &l.lit {
                    return Ok(json!({"number":{"value":b.value()}}));
                }
                if let syn::Lit::Char(c) = &l.lit {
                    return Ok(json!({"character":{"code": u32::from(c.value())}}));
                }
                if let syn::Lit::Str(t) = &l.lit {
                    return Ok(json!({"text":{"value":t.value()}}));
                }
                if let syn::Lit::Int(n) = &l.lit {
                    if !matches!(n.suffix(), "" | "usize" | "u8" | "u16" | "u32" | "u64") {
                        return Err("expected a natural literal".into());
                    }
                    return Ok(
                        json!({"number":{"value":n.base10_parse::<u64>().map_err(|e| e.to_string())?}}),
                    );
                }
                let syn::Lit::Float(n) = &l.lit else {
                    return Err("expected f64 literal".into());
                };
                if !matches!(n.suffix(), "" | "f64") {
                    return Err("expected f64 literal".into());
                }
                let digits = n.base10_digits();
                let whole = digits
                    .strip_suffix(".0")
                    .and_then(|v| v.parse::<u64>().ok());
                match whole {
                    Some(0) => Ok(builtin("zero")),
                    Some(1) => Ok(builtin("one")),
                    Some(v) if v <= (1 << 53) => Ok(json!({"scalarInteger":{"value":v}})),
                    _ => {
                        let value = n.base10_parse::<f64>().map_err(|e| e.to_string())?;
                        if !value.is_finite() {
                            return Err("nonfinite f64 literal".into());
                        }
                        Ok(app(
                            interface("literal_f64_bits"),
                            json!({"number": {"value": value.to_bits()}}),
                        ))
                    }
                }
            }
            Expr::Range(r) if matches!(r.limits, syn::RangeLimits::HalfOpen(_)) => {
                attributes(&r.attrs)?;
                let (Some(start), Some(end)) = (&r.start, &r.end) else {
                    return Err("expected bounded range".into());
                };
                let Expr::Lit(start) = start.as_ref() else {
                    return Err("expected zero range start".into());
                };
                if matches!(start.lit, syn::Lit::Float(_)) {
                    return Ok(pair(
                        self.expr(&Expr::Lit(start.clone()), scope)?,
                        self.expr(end, scope)?,
                    ));
                }
                let syn::Lit::Int(zero) = &start.lit else {
                    return Err("expected integer range start".into());
                };
                attributes(&start.attrs)?;
                if zero.base10_digits() != "0" || !matches!(zero.suffix(), "" | "usize") {
                    return Err("only ranges from zero to a usize bound are supported".into());
                }
                Ok(app(builtin("range"), self.expr(end, scope)?))
            }
            Expr::Array(a) => {
                attributes(&a.attrs)?;
                let mut out = builtin("nil");
                for v in a.elems.iter().rev() {
                    out = apps(builtin("cons"), [self.expr(v, scope)?, out]);
                }
                Ok(out)
            }
            Expr::Tuple(t) => {
                attributes(&t.attrs)?;
                if t.elems.is_empty() {
                    return Ok(builtin("unit"));
                }
                if t.elems.len() == 1 {
                    return Ok(app(
                        builtin("singletonTuple"),
                        self.expr(&t.elems[0], scope)?,
                    ));
                }
                let items = t
                    .elems
                    .iter()
                    .map(|e| self.expr(e, scope))
                    .collect::<Result<Vec<_>>>()?;
                Ok(tuple(&items))
            }
            Expr::MethodCall(m) if m.turbofish.is_some() => {
                attributes(&m.attrs)?;
                let name = m.method.to_string();
                if !matches!(
                    name.as_str(),
                    "extract" | "is_instance_of" | "parse" | "collect" | "get_type" | "add_class"
                ) || !m.args.is_empty()
                {
                    return Err("unsupported generic method".into());
                }
                let params = m.turbofish.as_ref().ok_or("missing type argument")?;
                let Some(syn::GenericArgument::Type(Type::Path(ty))) =
                    params.args.first().filter(|_| params.args.len() == 1)
                else {
                    return Err("expected one named type argument".into());
                };
                if ty.qself.is_some() {
                    return Err("qualified self type argument".into());
                }
                let ty = if ty.path.segments.len() == 1 && ty.path.segments[0].ident == "PyRef" {
                    let syn::PathArguments::AngleBracketed(params) = &ty.path.segments[0].arguments
                    else {
                        return Err("expected PyRef parameters".into());
                    };
                    let args: Vec<_> = params.args.iter().collect();
                    let [syn::GenericArgument::Lifetime(_), syn::GenericArgument::Type(Type::Path(inner))] =
                        args.as_slice()
                    else {
                        return Err("expected PyRef lifetime and named type".into());
                    };
                    if inner.qself.is_some() {
                        return Err("unsupported qualified PyRef type".into());
                    }
                    format!("PyRef_{}", path(&inner.path)?.replace("::", "_"))
                } else {
                    path(&ty.path)?.replace("::", "_")
                };
                Ok(app(
                    interface(&format!("method_{name}_{ty}")),
                    self.expr(&m.receiver, scope)?,
                ))
            }
            Expr::Macro(m) if m.mac.path.is_ident("include_str") => {
                attributes(&m.attrs)?;
                let file = m
                    .mac
                    .parse_body::<syn::LitStr>()
                    .map_err(|e| e.to_string())?;
                Ok(app(
                    interface("macro_include_str"),
                    json!({"text":{"value":file.value()}}),
                ))
            }
            Expr::Macro(m) if m.mac.path.is_ident("vec") => {
                attributes(&m.attrs)?;
                let items = m
                    .mac
                    .parse_body_with(
                        syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_terminated,
                    )
                    .map_err(|e| e.to_string())?;
                let mut out = builtin("nil");
                for v in items.iter().rev() {
                    out = apps(builtin("cons"), [self.expr(v, scope)?, out]);
                }
                Ok(out)
            }
            Expr::Macro(m) if m.mac.path.is_ident("matches") => {
                attributes(&m.attrs)?;
                let (value, pat) = m
                    .mac
                    .parse_body_with(|input: syn::parse::ParseStream| {
                        let value = input.parse::<Expr>()?;
                        input.parse::<syn::Token![,]>()?;
                        let pat = Pat::parse_multi_with_leading_vert(input)?;
                        input.parse::<Option<syn::Token![,]>>()?;
                        Ok((value, pat))
                    })
                    .map_err(|e| e.to_string())?;
                let patterns: Vec<&Pat> = match &pat {
                    Pat::Or(o) if o.attrs.is_empty() => o.cases.iter().collect(),
                    p => vec![p],
                };
                let mut arms = Vec::new();
                for p in patterns {
                    let mut nested = scope.clone();
                    let test = self.match_pattern(p, &mut nested)?;
                    if nested.locals != scope.locals {
                        return Err("matches! requires non-binding patterns".into());
                    }
                    arms.push(json!([test, builtin("truth")]));
                }
                arms.push(json!(["wildcard", builtin("falsehood")]));
                Ok(json!({"caseE":{"value":self.expr(&value, scope)?, "arms": arms}}))
            }
            Expr::Macro(m) if m.mac.path.is_ident("format") || m.mac.path.is_ident("write") => {
                attributes(&m.attrs)?;
                let args = m
                    .mac
                    .parse_body_with(
                        syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_terminated,
                    )
                    .map_err(|e| e.to_string())?;
                let values = args
                    .iter()
                    .map(|arg| self.expr(arg, scope))
                    .collect::<Result<Vec<_>>>()?;
                Ok(apps(
                    interface(&format!("macro_{}_{}", path(&m.mac.path)?, values.len())),
                    values,
                ))
            }
            Expr::MethodCall(m) if m.turbofish.is_none() => {
                attributes(&m.attrs)?;
                if self.receiver_call(x, scope)?.is_some() {
                    return Err("mutable receiver call must be explicitly sequenced".into());
                }
                let recv = self.expr(&m.receiver, scope)?;
                let name = m.method.to_string();
                if name == "values_mut" {
                    return Err("values_mut needs a supported update loop".into());
                }
                if name == "next" && matches!(m.receiver.as_ref(), Expr::Path(_)) {
                    return Err("a local iterator step must bind its result".into());
                }
                if matches!(
                    name.as_str(),
                    "insert"
                        | "shift_remove"
                        | "or_insert"
                        | "or_insert_with"
                        | "entry"
                        | "pop"
                        | "pop_front"
                        | "push"
                        | "push_back"
                        | "extend"
                        | "truncate"
                        | "sort"
                        | "sort_unstable_by_key"
                        | "sort_by"
                        | "swap_remove"
                ) {
                    return Err("map mutation in value position".into());
                }
                let mut args = vec![recv];
                for a in &m.args {
                    args.push(self.expr(a, scope)?);
                }
                Ok(apps(interface(&format!("method_{name}")), args))
            }
            Expr::Call(c) => {
                attributes(&c.attrs)?;
                let Expr::Path(p) = c.func.as_ref() else {
                    return Err("expected a named call".into());
                };
                attributes(&p.attrs)?;
                if p.qself.is_some() {
                    return Err("qualified self path".into());
                }
                let name = path(&p.path)?;
                let args = c
                    .args
                    .iter()
                    .map(|a| self.expr(a, scope))
                    .collect::<Result<Vec<_>>>()?;
                if scope.locals.contains(&name) {
                    if args.is_empty() {
                        return Ok(app(var(&name), builtin("unit")));
                    }
                    return Ok(apps(var(&name), args));
                }
                match (name.as_str(), args.len()) {
                    ("Ok", 1) if self.returns == Returns::Result => Ok(apps(builtin("ok"), args)),
                    ("Err", 1) if self.returns == Returns::Result => Ok(apps(builtin("err"), args)),
                    ("IndexMap::new", 0) => Ok(builtin("emptyMap")),
                    _ => Ok(apps(
                        interface(&format!("call_{}", name.replace("::", "_"))),
                        args,
                    )),
                }
            }
            Expr::Struct(s) if s.qself.is_none() && s.rest.is_none() => {
                attributes(&s.attrs)?;
                let mut name = path(&s.path)?;
                if name == "Self" {
                    name = self.owner.into();
                }
                let mut ctor = format!("record_{}", name.replace("::", "_"));
                let mut xs = vec![];
                for f in &s.fields {
                    attributes(&f.attrs)?;
                    let Member::Named(n) = &f.member else {
                        return Err("expected named record field".into());
                    };
                    ctor.push('_');
                    ctor.push_str(&n.to_string());
                    xs.push(self.expr(&f.expr, scope)?);
                }
                Ok(apps(interface(&ctor), xs))
            }
            _ => Err("unsupported expression in Rust fold".into()),
        }
    }

    fn statements(
        &self,
        ss: &[Stmt],
        scope: &Scope,
        tail: &dyn Fn(&Scope) -> Result<Term>,
    ) -> Result<Term> {
        let Some((stmt, rest)) = ss.split_first() else {
            return tail(scope);
        };
        let next = |s: &Scope| self.statements(rest, s, tail);
        match stmt {
            Stmt::Local(l) => {
                attributes(&l.attrs)?;
                let init = l.init.as_ref().ok_or("expected initialized local")?;
                let mut nested = scope.clone();
                if let Some((_, other)) = &init.diverge {
                    let Expr::Block(block) = other.as_ref() else {
                        return Err("expected let-else block".into());
                    };
                    attributes(&block.attrs)?;
                    if block.label.is_some()
                        || !matches!(
                            block.block.stmts.last(),
                            Some(Stmt::Expr(Expr::Return(_), Some(_)))
                        )
                    {
                        return Err(
                            "let-else block must end with an explicit return statement".into()
                        );
                    }
                    let matched = self.match_pattern(&l.pat, &mut nested)?;
                    let failure = self.statements(&block.block.stmts, scope, &|_| {
                        Err("let-else block may fall through".into())
                    })?;
                    return Ok(json!({"caseE":{
                        "value":self.expr(&init.expr, scope)?,
                        "arms":[[matched,next(&nested)?],["wildcard",failure]]
                    }}));
                }
                if let Pat::Struct(p) = &l.pat {
                    attributes(&p.attrs)?;
                    if p.qself.is_some() {
                        return Err("unsupported qualified record pattern".into());
                    }
                    let mut fields = Vec::new();
                    for f in &p.fields {
                        attributes(&f.attrs)?;
                        let Member::Named(field) = &f.member else {
                            return Err("expected a named field".into());
                        };
                        let names = pattern(&f.pat, &mut nested, true)?;
                        if names.len() != 1 {
                            return Err("expected a field binding".into());
                        }
                        fields.push((field.to_string(), names[0].clone()));
                    }
                    let mut body = next(&nested)?;
                    for (field, name) in fields.iter().rev() {
                        body = bind(
                            name,
                            app(interface(&format!("field_{field}")), var("#record")),
                            body,
                        );
                    }
                    return Ok(bind("#record", self.expr(&init.expr, scope)?, body));
                }
                let names = pattern(&l.pat, &mut nested, true)?;
                if matches!(l.pat, Pat::Wild(_)) {
                    if let Some((local, effect)) = self.local_action(&init.expr, scope)? {
                        return Ok(bind(&local, app(builtin("snd"), effect), next(scope)?));
                    }
                }
                if let Expr::MethodCall(m) = init.expr.as_ref() {
                    if m.method == "or_insert" {
                        attributes(&m.attrs)?;
                        let Expr::MethodCall(e) = m.receiver.as_ref() else {
                            return Err("expected map entry".into());
                        };
                        attributes(&e.attrs)?;
                        if names.len() != 1
                            || m.turbofish.is_some()
                            || e.turbofish.is_some()
                            || e.method != "entry"
                            || e.args.len() != 1
                            || m.args.len() != 1
                        {
                            return Err("unsupported entry borrow".into());
                        }
                        let map = scope.mutable(&e.receiver)?;
                        let k = self.expr(&e.args[0], scope)?;
                        let d = self.expr(&m.args[0], scope)?;
                        // Evaluate the entry key and default once, before the borrow.
                        let key = format!("#key_{}", names[0]);
                        let default = format!("#default_{}", names[0]);
                        nested
                            .slots
                            .insert(names[0].clone(), (map.clone(), var(&key), var(&default)));
                        return Ok(bind(
                            &key,
                            k,
                            bind(
                                &default,
                                d,
                                bind(
                                    &map,
                                    apps(builtin("ensure"), [var(&map), var(&key), var(&default)]),
                                    next(&nested)?,
                                ),
                            ),
                        ));
                    }
                }
                if let Expr::MethodCall(pop) = init.expr.as_ref() {
                    let operation = match pop.method.to_string().as_str() {
                        "next"
                            if pop.args.is_empty()
                                && matches!(pop.receiver.as_ref(), Expr::Path(_)) =>
                        {
                            Some("method_next_step")
                        }
                        "swap_remove" if pop.args.len() == 1 => Some("method_swap_remove"),
                        _ => None,
                    };
                    if let Some(operation) = operation {
                        attributes(&pop.attrs)?;
                        if pop.turbofish.is_some() {
                            return Err(
                                "unsupported type arguments on a mutable container operation"
                                    .into(),
                            );
                        }
                        let local = scope.mutable(&pop.receiver)?;
                        let mut args = vec![var(&local)];
                        for arg in &pop.args {
                            args.push(self.expr(arg, scope)?);
                        }
                        return Ok(bind(
                            "#step",
                            apps(interface(operation), args),
                            bind(
                                &local,
                                app(builtin("snd"), var("#step")),
                                unpack(&names, app(builtin("fst"), var("#step")), next(&nested)?),
                            ),
                        ));
                    }
                    if (pop.method == "pop" || pop.method == "pop_front")
                        && pop.args.is_empty()
                        && pop.turbofish.is_none()
                    {
                        attributes(&pop.attrs)?;
                        let stack = scope.mutable(&pop.receiver)?;
                        return Ok(bind(
                            "#top",
                            app(
                                builtin(if pop.method == "pop" {
                                    "vecLast?"
                                } else {
                                    "head?"
                                }),
                                var(&stack),
                            ),
                            bind(
                                &stack,
                                app(
                                    builtin(if pop.method == "pop" {
                                        "vecInit"
                                    } else {
                                        "tail"
                                    }),
                                    var(&stack),
                                ),
                                unpack(&names, var("#top"), next(&nested)?),
                            ),
                        ));
                    }
                }
                let body = next(&nested)?;
                if let Some(call) = self.receiver_call(&init.expr, scope)? {
                    return Ok(bind(
                        "#effect",
                        call,
                        bind(
                            "self",
                            app(builtin("snd"), var("#effect")),
                            unpack(&names, app(builtin("fst"), var("#effect")), body),
                        ),
                    ));
                }
                if self.receiver_effects.is_none()
                    && self.returns != Returns::Value
                    && matches!(init.expr.as_ref(), Expr::If(_) | Expr::Block(_))
                {
                    let value = self.branch_result(&init.expr, scope)?;
                    return Ok(apps(
                        self.returns.bind()?,
                        [value, lam("#value", unpack(&names, var("#value"), body))],
                    ));
                }
                if let Expr::Try(t) = init.expr.as_ref() {
                    attributes(&t.attrs)?;
                    return self.result_bind(
                        &t.expr,
                        scope,
                        "#value",
                        unpack(&names, var("#value"), body),
                    );
                }
                let value = self.expr(&init.expr, scope)?;
                Ok(bind("#value", value, unpack(&names, var("#value"), body)))
            }
            Stmt::Expr(Expr::While(w), _) if w.label.is_none() => {
                attributes(&w.attrs)?;
                if self.returns == Returns::Value || self.receiver_effects.is_some() {
                    return Err(
                        "while requires an Option or Result computation without receiver effects"
                            .into(),
                    );
                }
                let state = &scope.mutable;
                let initial = tuple(&state.iter().map(|n| var(n)).collect::<Vec<_>>());
                let mut inside = scope.clone();
                inside.inside_loop = true;
                inside.break_state = Some(initial.clone());
                let advance = self
                    .returns
                    .success(app(builtin("loopYield"), initial.clone()));
                inside.continue_state = Some(advance.clone());
                let body = self.statements(&w.body.stmts, &inside, &|_| Ok(advance.clone()))?;
                let test = self.expr(&w.cond, scope)?;
                let stop = self
                    .returns
                    .success(app(builtin("loopDone"), initial.clone()));
                let step = lam(
                    "#state",
                    unpack(
                        state,
                        var("#state"),
                        json!({"ite":{"test":test,"yes":body,"no":stop}}),
                    ),
                );
                let run = if self.returns == Returns::Result {
                    apps(
                        builtin("whileResult"),
                        [interface("diverged"), step, initial],
                    )
                } else {
                    apps(builtin("whileOption"), [step, initial])
                };
                Ok(apps(
                    self.returns.bind()?,
                    [
                        run,
                        lam("#state", unpack(state, var("#state"), next(scope)?)),
                    ],
                ))
            }
            Stmt::Expr(Expr::ForLoop(f), _) if f.label.is_none() => {
                attributes(&f.attrs)?;
                // Fallible stateful loops also have to return the receiver on
                // early exit. Pure for-loops can carry it with the other locals.
                if self.receiver_effects.is_some() && self.returns != Returns::Value {
                    return Err("fallible loops with a stateful receiver are unsupported".into());
                }
                if let Expr::MethodCall(values) = f.expr.as_ref() {
                    if values.method == "values_mut" {
                        attributes(&values.attrs)?;
                        let Expr::Field(field) = values.receiver.as_ref() else {
                            return Err("expected a map field in values_mut".into());
                        };
                        attributes(&field.attrs)?;
                        let Member::Named(name) = &field.member else {
                            return Err("expected a named map field".into());
                        };
                        if self.receiver_effects.is_none()
                            || scope.local(&field.base)? != "self"
                            || values.turbofish.is_some()
                            || !values.args.is_empty()
                        {
                            return Err("expected self.field.values_mut()".into());
                        }
                        let [Stmt::Expr(Expr::MethodCall(update), Some(_))] = &f.body.stmts[..]
                        else {
                            return Err("values_mut needs one independent update per value".into());
                        };
                        attributes(&update.attrs)?;
                        let mut local = scope.clone();
                        let item = pattern(&f.pat, &mut local, false)?;
                        if item.len() != 1
                            || update.turbofish.is_some()
                            || local.local(&update.receiver)? != item[0]
                        {
                            return Err("expected a call on the current map value".into());
                        }
                        let mut action = app(
                            interface(&format!("update_{}", update.method)),
                            var("#entry"),
                        );
                        for arg in &update.args {
                            action = app(action, self.expr(arg, scope)?);
                        }
                        let old = app(interface(&format!("field_{name}")), var("self"));
                        let new = apps(builtin("mapValues"), [lam("#entry", action), old]);
                        let state = apps(interface(&format!("set_{name}")), [var("self"), new]);
                        return Ok(bind("self", state, next(scope)?));
                    }
                }
                let iter = self.expr(&f.expr, scope)?;
                let state = &scope.mutable;
                let initial = tuple(&state.iter().map(|n| var(n)).collect::<Vec<_>>());
                let mut inside = scope.clone();
                inside.inside_loop = true;
                let mut breaks = HasBreak::default();
                syn::visit::Visit::visit_block(&mut breaks, &f.body);
                inside.break_state = breaks.0.then(|| initial.clone());
                inside.continue_state = Some(self.returns.success(if breaks.0 {
                    app(builtin("loopYield"), initial.clone())
                } else {
                    initial.clone()
                }));
                let items = pattern(&f.pat, &mut inside, false)?;
                let body = self.statements(&f.body.stmts, &inside, &|_| {
                    Ok(self.returns.success(if breaks.0 {
                        app(builtin("loopYield"), initial.clone())
                    } else {
                        initial.clone()
                    }))
                })?;
                let step = lam(
                    "#state",
                    lam(
                        "#item",
                        unpack(state, var("#state"), unpack(&items, var("#item"), body)),
                    ),
                );
                let fold = apps(
                    builtin(match (breaks.0, self.returns) {
                        (true, Returns::Value) => "foldUntil",
                        (true, _) => "foldUntilM",
                        (false, Returns::Value) => "fold",
                        (false, _) => "foldM",
                    }),
                    [step, initial, iter],
                );
                let body = unpack(state, var("#state"), next(scope)?);
                Ok(if self.returns != Returns::Value {
                    apps(self.returns.bind()?, [fold, lam("#state", body)])
                } else {
                    bind("#state", fold, body)
                })
            }
            Stmt::Expr(Expr::Match(m), _) => {
                let after = next(scope)?;
                self.cases(m, scope, &|body, arm_scope| {
                    let Expr::Block(b) = body else {
                        if !matches!(
                            body,
                            Expr::Break(_)
                                | Expr::Continue(_)
                                | Expr::Return(_)
                                | Expr::Assign(_)
                                | Expr::Binary(_)
                                | Expr::MethodCall(_)
                        ) {
                            return Err("unsupported statement match arm".into());
                        }
                        let stmt = Stmt::Expr(body.clone(), Some(Default::default()));
                        return self.statements(&[stmt], arm_scope, &|_| Ok(after.clone()));
                    };
                    attributes(&b.attrs)?;
                    if b.label.is_some() {
                        return Err("unexpected block label".into());
                    }
                    self.statements(&b.block.stmts, arm_scope, &|_| Ok(after.clone()))
                })
            }
            Stmt::Expr(Expr::Block(b), _) if b.label.is_none() => {
                attributes(&b.attrs)?;
                let after = next(scope)?;
                self.statements(&b.block.stmts, scope, &|_| Ok(after.clone()))
            }
            Stmt::Expr(Expr::If(i), _) => {
                attributes(&i.attrs)?;
                // Branch-local declarations cannot escape the Rust block.
                let after = next(scope)?;
                let no = if let Some((_, alt)) = &i.else_branch {
                    match alt.as_ref() {
                        Expr::Block(b) => {
                            attributes(&b.attrs)?;
                            if b.label.is_some() {
                                return Err("unexpected block label".into());
                            }
                            self.statements(&b.block.stmts, scope, &|_| Ok(after.clone()))?
                        }
                        Expr::If(_) => {
                            self.statements(&[Stmt::Expr(*alt.clone(), None)], scope, &|_| {
                                Ok(after.clone())
                            })?
                        }
                        _ => return Err("expected else block or else if".into()),
                    }
                } else {
                    after.clone()
                };
                if let Expr::Let(cond) = i.cond.as_ref() {
                    attributes(&cond.attrs)?;
                    if matches!(cond.pat.as_ref(), Pat::TupleStruct(p)
                        if !p.path.is_ident("Some"))
                    {
                        let mut local = scope.clone();
                        let branch = self.match_pattern(&cond.pat, &mut local)?;
                        let yes =
                            self.statements(&i.then_branch.stmts, &local, &|_| Ok(after.clone()))?;
                        return Ok(json!({"caseE":{
                            "value": self.expr(&cond.expr, scope)?,
                            "arms": [[branch, yes], ["wildcard", no]]
                        }}));
                    }
                    let Pat::TupleStruct(pat) = cond.pat.as_ref() else {
                        return Err("expected a Some, Ok or Err binding in if let".into());
                    };
                    if !pat.attrs.is_empty()
                        || pat.qself.is_some()
                        || !pat.path.is_ident("Some")
                        || pat.elems.len() != 1
                    {
                        return Err("only a unary Some pattern is supported in if let".into());
                    }
                    let mut with_some = scope.clone();
                    let names = pattern(&pat.elems[0], &mut with_some, false)?;
                    let yes =
                        self.statements(&i.then_branch.stmts, &with_some, &|_| Ok(after.clone()))?;
                    if let Expr::MethodCall(m) = cond.expr.as_ref() {
                        if m.method == "shift_remove" && m.turbofish.is_none() {
                            attributes(&m.attrs)?;
                            let (owner, updated) = self
                                .field_mutation(m, scope)?
                                .ok_or("expected an owned map field")?;
                            let value = apps(
                                interface("method_get"),
                                [
                                    self.expr(&m.receiver, scope)?,
                                    self.expr(&m.args[0], scope)?,
                                ],
                            );
                            let branch = apps(
                                builtin("optionCase"),
                                [
                                    var("#removed"),
                                    lam("#value", unpack(&names, var("#value"), yes)),
                                    no,
                                ],
                            );
                            return Ok(bind("#removed", value, bind(&owner, updated, branch)));
                        }
                    }
                    return Ok(apps(
                        builtin("optionCase"),
                        [
                            self.expr(&cond.expr, scope)?,
                            lam("#value", unpack(&names, var("#value"), yes)),
                            no,
                        ],
                    ));
                }
                let yes = self.statements(&i.then_branch.stmts, scope, &|_| Ok(after.clone()))?;
                Ok(json!({"ite":{"test":self.expr(&i.cond,scope)?,"yes":yes,"no":no}}))
            }
            Stmt::Expr(Expr::Continue(c), _) if c.label.is_none() => {
                attributes(&c.attrs)?;
                scope
                    .continue_state
                    .clone()
                    .ok_or_else(|| "continue outside loop".into())
            }
            Stmt::Expr(Expr::Break(b), _) if b.label.is_none() && b.expr.is_none() => {
                attributes(&b.attrs)?;
                let state = scope
                    .break_state
                    .clone()
                    .ok_or("break outside bounded loop")?;
                Ok(self.returns.success(app(builtin("loopDone"), state)))
            }
            Stmt::Expr(Expr::Return(r), Some(_)) => {
                attributes(&r.attrs)?;
                let value = match r.expr.as_deref() {
                    Some(x) => self.tail_value(x, scope)?,
                    None if self.receiver_effects.is_some() && self.returns == Returns::Value => {
                        pair(builtin("unit"), var("self"))
                    }
                    None => return Err("expected a return value".into()),
                };
                if scope.inside_loop {
                    let failure = match self.returns {
                        Returns::Option => value == builtin("none"),
                        Returns::Result => value.pointer("/app/f") == Some(&builtin("err")),
                        Returns::Value => false,
                    };
                    if !failure {
                        return Err(
                            "only a propagated failure may return from inside a fold".into()
                        );
                    }
                }
                Ok(value)
            }
            Stmt::Expr(Expr::Try(t), Some(_)) if self.returns != Returns::Value => {
                attributes(&t.attrs)?;
                self.discarded_try(&t.expr, scope, next(scope)?)
            }
            Stmt::Expr(Expr::Assign(a), Some(_)) => {
                attributes(&a.attrs)?;
                let after = next(scope)?;
                let target = match a.left.as_ref() {
                    Expr::Unary(u)
                        if self.receiver_effects.is_some()
                            && matches!(u.op, syn::UnOp::Deref(_))
                            && scope.local(&u.expr)? == "self" =>
                    {
                        attributes(&u.attrs)?;
                        "self".to_owned()
                    }
                    Expr::Field(f) => {
                        attributes(&f.attrs)?;
                        let name =
                            if self.receiver_effects.is_some() && scope.local(&f.base)? == "self" {
                                "self".to_owned()
                            } else {
                                scope.mutable(&f.base)?
                            };
                        let Member::Named(field) = &f.member else {
                            return Err("expected a named local field".into());
                        };
                        let value = self.expr(&a.right, scope)?;
                        return Ok(bind(
                            &name,
                            apps(interface(&format!("set_{field}")), [var(&name), value]),
                            after,
                        ));
                    }
                    target => scope.mutable(target)?,
                };
                if let Expr::Try(t) = a.right.as_ref() {
                    attributes(&t.attrs)?;
                    return self.result_bind(
                        &t.expr,
                        scope,
                        "#value",
                        bind(&target, var("#value"), after),
                    );
                }
                Ok(bind(&target, self.expr(&a.right, scope)?, after))
            }
            Stmt::Expr(Expr::Binary(b), Some(_)) => {
                attributes(&b.attrs)?;
                let op = match b.op {
                    BinOp::AddAssign(_) => "add",
                    BinOp::SubAssign(_) => "sub",
                    BinOp::MulAssign(_) => "mul",
                    BinOp::DivAssign(_) => "div",
                    _ => return Err("unsupported compound assignment".into()),
                };
                let value = apps(
                    builtin(op),
                    [self.expr(&b.left, scope)?, self.expr(&b.right, scope)?],
                );
                if let Expr::Field(f) = b.left.as_ref() {
                    let name = scope.local(&f.base)?;
                    if self.receiver_effects.is_none() || name != "self" {
                        scope.mutable(&f.base)?;
                    }
                    let Member::Named(field) = &f.member else {
                        return Err("expected a named field for compound assignment".into());
                    };
                    return Ok(bind(
                        &name,
                        apps(interface(&format!("set_{field}")), [var(&name), value]),
                        next(scope)?,
                    ));
                }
                if let Expr::Unary(u) = b.left.as_ref() {
                    let n = scope.local(&u.expr)?;
                    let (map, k, _) = scope.slots.get(&n).ok_or("expected entry slot")?;
                    Ok(bind(
                        map,
                        apps(builtin("insert"), [var(map), k.clone(), value]),
                        next(scope)?,
                    ))
                } else {
                    Ok(bind(&scope.mutable(&b.left)?, value, next(scope)?))
                }
            }
            Stmt::Expr(x @ Expr::Call(c), Some(_))
                if matches!(c.func.as_ref(), Expr::Path(p) if p.path.is_ident("drop"))
                    && c.args.len() == 1
                    && !scope.locals.contains("drop") =>
            {
                // Consumers must supply the contract for the discarded value.
                // Destructors that change modeled state are outside this fragment.
                Ok(bind("#drop", self.expr(x, scope)?, next(scope)?))
            }
            Stmt::Expr(Expr::MethodCall(m), Some(_)) if m.turbofish.is_none() => {
                attributes(&m.attrs)?;
                if let Some(call) = self.receiver_call(&Expr::MethodCall(m.clone()), scope)? {
                    return Ok(bind("self", app(builtin("snd"), call), next(scope)?));
                }
                if let Some((owner, state)) = self.field_mutation(m, scope)? {
                    return Ok(bind(&owner, state, next(scope)?));
                }
                if m.method == "hash" && m.args.len() == 1 {
                    if let Some(state) = &scope.hasher {
                        if scope.local(&m.args[0])? != *state {
                            return Err("expected the borrowed hasher".into());
                        }
                        let updated = apps(
                            interface("method_hash"),
                            [self.expr(&m.receiver, scope)?, var(state)],
                        );
                        return Ok(bind(state, updated, next(scope)?));
                    }
                    if let Expr::Reference(argument) = &m.args[0] {
                        if argument.mutability.is_some() {
                            attributes(&argument.attrs)?;
                            let state = scope.mutable(&argument.expr)?;
                            let updated = apps(
                                interface("method_hash"),
                                [self.expr(&m.receiver, scope)?, var(&state)],
                            );
                            return Ok(bind(&state, updated, next(scope)?));
                        }
                    }
                }
                let map = scope.mutable(&m.receiver)?;
                if (m.method == "sort_keys" || m.method == "sort") && m.args.is_empty() {
                    return Ok(bind(
                        &map,
                        app(interface(&format!("method_{}", m.method)), var(&map)),
                        next(scope)?,
                    ));
                }
                if (m.method == "sort_unstable_by_key" || m.method == "sort_by")
                    && m.args.len() == 1
                {
                    return Ok(bind(
                        &map,
                        apps(
                            interface(&format!("method_{}", m.method)),
                            [var(&map), self.expr(&m.args[0], scope)?],
                        ),
                        next(scope)?,
                    ));
                }
                let op = match (m.method.to_string().as_str(), m.args.len()) {
                    ("extend", 1) => "append",
                    ("truncate", 1) => "truncate",
                    ("push" | "push_back", 1) => "push",
                    ("shift_remove", 1) => "erase",
                    ("insert", 2) => "insert",
                    _ => {
                        // A statement on a mutable local discards the return value.
                        // Require a separate contract returning the updated receiver.
                        let mut args = vec![var(&map)];
                        for a in &m.args {
                            args.push(self.expr(a, scope)?);
                        }
                        let update = apps(interface(&format!("update_{}", m.method)), args);
                        return Ok(bind(&map, update, next(scope)?));
                    }
                };
                let mut args = vec![var(&map)];
                for a in &m.args {
                    args.push(self.expr(a, scope)?);
                }
                Ok(bind(&map, apps(builtin(op), args), next(scope)?))
            }
            _ => Err("unsupported statement in Rust fold".into()),
        }
    }

    fn tail_value(&self, x: &Expr, scope: &Scope) -> Result<Term> {
        match x {
            Expr::If(i) => {
                attributes(&i.attrs)?;
                let (_, other) = i.else_branch.as_ref().ok_or("tail if needs an else")?;
                let no = self.tail_value(other, scope)?;
                let block = Expr::Block(syn::ExprBlock {
                    attrs: vec![],
                    label: None,
                    block: i.then_branch.clone(),
                });
                if let Expr::Let(cond) = i.cond.as_ref() {
                    attributes(&cond.attrs)?;
                    let mut local = scope.clone();
                    let pattern = self.match_pattern(&cond.pat, &mut local)?;
                    let yes = self.tail_value(&block, &local)?;
                    return Ok(json!({"caseE":{
                        "value": self.expr(&cond.expr, scope)?,
                        "arms": [[pattern, yes], ["wildcard", no]]
                    }}));
                }
                let yes = self.tail_value(&block, scope)?;
                Ok(json!({"ite":{"test":self.expr(&i.cond,scope)?,"yes":yes,"no":no}}))
            }
            Expr::Match(m) => self.cases(m, scope, &|b, s| self.tail_value(b, s)),
            Expr::Block(b) if b.label.is_none() => {
                attributes(&b.attrs)?;
                let Some((Stmt::Expr(tail, None), stmts)) = b.block.stmts.split_last() else {
                    return Err("expected block tail".into());
                };
                self.statements(stmts, scope, &|s| self.tail_value(tail, s))
            }
            _ if self.receiver_effects.is_some() => {
                if let Some(call) = self.receiver_call(x, scope)? {
                    return Ok(call);
                }
                Ok(pair(self.expr(x, scope)?, var("self")))
            }
            _ => self.expr(x, scope),
        }
    }

    fn function(&self, sig: &Signature, block: &Block) -> Result<Term> {
        if sig.asyncness.is_some()
            || sig.unsafety.is_some()
            || sig.abi.is_some()
            || sig.variadic.is_some()
            || !function_generics(&sig.generics)
        {
            return Err("unsupported loop signature".into());
        }
        if self.receiver_effects.is_some()
            && !sig
                .receiver()
                .is_some_and(|r| r.reference.is_some() && r.mutability.is_some())
        {
            return Err("stateful extraction needs an &mut self receiver".into());
        }
        let mut scope = Scope::default();
        let mut args = Vec::new();
        for arg in &sig.inputs {
            match arg {
                FnArg::Receiver(r) if r.colon_token.is_none() => {
                    attributes(&r.attrs)?;
                    scope.declare("self", self.receiver_effects.is_some())?;
                    args.push(vec!["self".into()]);
                }
                FnArg::Typed(p) => {
                    attributes(&p.attrs)?;
                    args.push(pattern(&p.pat, &mut scope, true)?);
                }
                _ => return Err("unsupported loop argument".into()),
            }
        }
        let body = if let Some((Stmt::Expr(tail, None), stmts)) = block
            .stmts
            .split_last()
            .filter(|_| !matches!(sig.output, syn::ReturnType::Default))
        {
            self.statements(stmts, &scope, &|s| self.tail_value(tail, s))?
        } else if self.receiver_effects.is_some() && matches!(sig.output, syn::ReturnType::Default)
        {
            self.statements(&block.stmts, &scope, &|_| {
                Ok(pair(builtin("unit"), var("self")))
            })?
        } else if sig.ident == "hash"
            && matches!(sig.output, syn::ReturnType::Default)
            && sig.inputs.len() == 2
            && sig
                .receiver()
                .is_some_and(|r| r.reference.is_some() && r.mutability.is_none())
        {
            // Hash::hash has no tail value. Its observable result is the final
            // state of the borrowed hasher, including updates made in loops.
            let Some(FnArg::Typed(p)) = sig.inputs.last() else {
                return Err("missing hasher".into());
            };
            if !matches!(p.ty.as_ref(), Type::Reference(r) if r.mutability.is_some()) {
                return Err("expected a mutable hasher reference".into());
            }
            let Pat::Ident(i) = p.pat.as_ref() else {
                return Err("expected a hasher name".into());
            };
            let state = i.ident.to_string();
            if i.mutability.is_some() {
                return Err("cannot rebind a borrowed hasher".into());
            }
            scope.hasher = Some(state.clone());
            scope.mutable.push(state.clone());
            self.statements(&block.stmts, &scope, &|_| Ok(var(&state)))?
        } else {
            return Err("expected loop function tail".into());
        };
        Ok(args
            .iter()
            .enumerate()
            .rev()
            .fold(body, |body, (i, names)| {
                if let [name] = names.as_slice() {
                    lam(name, body)
                } else {
                    let tuple = format!("#argument{i}");
                    lam(&tuple, unpack(names, var(&tuple), body))
                }
            }))
    }
}

fn function_generics(generics: &syn::Generics) -> bool {
    generics.where_clause.is_none() && generics.params.iter().all(|p| match p {
        syn::GenericParam::Lifetime(l) => l.attrs.is_empty() && l.bounds.is_empty(),
        syn::GenericParam::Type(t) => t.attrs.is_empty() && t.default.is_none() && t.bounds.iter().all(|b|
            matches!(b, syn::TypeParamBound::Trait(tr) if tr.lifetimes.is_none()
                && matches!(tr.modifier, syn::TraitBoundModifier::None) && tr.path.get_ident().is_some())),
        _ => false,
    })
}

fn owner_name(ty: &Type, generics: &syn::Generics) -> Option<String> {
    if let Some(name) = type_name(ty) {
        return Some(name);
    }
    let Type::Path(p) = ty else { return None };
    if p.qself.is_some() || p.path.leading_colon.is_some() || p.path.segments.len() != 1 {
        return None;
    }
    let seg = p.path.segments.first()?;
    let syn::PathArguments::AngleBracketed(params) = &seg.arguments else {
        return None;
    };
    params
        .args
        .iter()
        .all(|arg| match arg {
            syn::GenericArgument::Lifetime(_) => true,
            syn::GenericArgument::Type(Type::Path(p)) if p.qself.is_none() => {
                generics.type_params().any(|t| p.path.is_ident(&t.ident))
            }
            _ => false,
        })
        .then(|| seg.ident.to_string())
}

pub(super) fn extract(
    file: &syn::File,
    selector: &str,
    stateful: bool,
    pyo3: bool,
) -> Result<Term> {
    attributes(&file.attrs)?;
    let (owner, trait_name, method) = match selector.split_once("::") {
        None => ("", None, selector),
        Some((owner, suffix)) => match suffix.rsplit_once("::") {
            None => (owner, None, suffix),
            Some((trait_path, method)) => {
                let parsed = syn::parse_str::<Path>(trait_path)
                    .map_err(|_| format!("invalid trait path in selector: {trait_path}"))?;
                (owner, Some(parsed), method)
            }
        },
    };
    let function_items = file
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Fn(f) => Some(f.sig.ident.to_string()),
            _ => None,
        })
        .collect();
    let mut sizes = BTreeMap::new();
    for item in &file.items {
        let Item::Const(c) = item else { continue };
        if !c.attrs.is_empty() || !matches!(&*c.ty, Type::Path(p) if p.path.is_ident("usize")) {
            continue;
        }
        if let Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Int(n),
            ..
        }) = &*c.expr
        {
            let size = n.base10_parse().map_err(|_| "invalid usize constant")?;
            if sizes.insert(c.ident.to_string(), size).is_some() {
                return Err("ambiguous usize constant".into());
            }
        }
    }
    let mut methods = BTreeSet::new();
    if stateful {
        for item in &file.items {
            let Item::Impl(i) = item else { continue };
            if owner_name(&i.self_ty, &i.generics).as_deref() != Some(owner) || i.trait_.is_some() {
                continue;
            }
            for member in &i.items {
                if let ImplItem::Fn(f) = member {
                    if f.sig.receiver().is_some_and(|r| r.mutability.is_some()) {
                        methods.insert(f.sig.ident.to_string());
                    }
                }
            }
        }
    }
    let mut found = Vec::new();
    for item in &file.items {
        if owner.is_empty() {
            if let Item::Fn(f) = item {
                if f.sig.ident == method {
                    for attr in &f.attrs {
                        if pyo3
                            && attr.path().is_ident("pymodule")
                            && matches!(attr.meta, syn::Meta::Path(_))
                        {
                            continue;
                        }
                        attributes(std::slice::from_ref(attr))?;
                    }
                    found.push(
                        Lower {
                            function_items: &function_items,
                            sizes: &sizes,
                            owner,
                            returns: Returns::of(&f.sig),
                            receiver_effects: stateful.then_some(&methods),
                        }
                        .function(&f.sig, &f.block)?,
                    );
                }
            }
            continue;
        }
        let Item::Impl(i) = item else { continue };
        let ty = match i.self_ty.as_ref() {
            Type::Reference(r) if r.mutability.is_none() && owner.starts_with('&') => {
                owner_name(&r.elem, &i.generics).map(|s| format!("&{s}"))
            }
            ty => owner_name(ty, &i.generics),
        };
        if ty.as_deref() != Some(owner) {
            continue;
        }
        match (&i.trait_, &trait_name) {
            (None, None) => {}
            (Some((None, implemented, _)), Some(requested)) if implemented == requested => {}
            _ => continue,
        }
        for member in &i.items {
            let ImplItem::Fn(f) = member else { continue };
            if f.sig.ident != method {
                continue;
            }
            if pyo3 {
                // PyO3's generated ABI wrappers are outside the source-body semantics.
                // Keep all other attributes subject to the ordinary fail-closed check.
                for attr in &i.attrs {
                    if !(attr.path().is_ident("pymethods")
                        && matches!(attr.meta, syn::Meta::Path(_)))
                    {
                        attributes(std::slice::from_ref(attr))?;
                    }
                }
                for attr in &f.attrs {
                    if attr.path().is_ident("allow")
                        && attr
                            .parse_args::<syn::Ident>()
                            .is_ok_and(|lint| lint == "non_snake_case")
                    {
                        continue;
                    }
                    if (attr.path().is_ident("staticmethod")
                        || attr.path().is_ident("classmethod")
                        || attr.path().is_ident("getter")
                        || attr.path().is_ident("setter")
                        || attr.path().is_ident("new"))
                        && matches!(attr.meta, syn::Meta::Path(_))
                    {
                        continue;
                    }
                    if attr.path().is_ident("pyo3") {
                        attr.parse_nested_meta(|meta| {
                            if meta.path.is_ident("name") {
                                let _: syn::LitStr = meta.value()?.parse()?;
                                return Ok(());
                            }
                            if !meta.path.is_ident("signature") {
                                return Err(meta.error("unsupported PyO3 metadata"));
                            }
                            let _: syn::Expr = meta.value()?.parse()?;
                            Ok(())
                        })
                        .map_err(|e| e.to_string())?;
                    } else {
                        attributes(std::slice::from_ref(attr))?;
                    }
                }
            } else {
                attributes(&i.attrs)?;
                attributes(&f.attrs)?;
            }
            if !function_generics(&i.generics) {
                return Err("generic loop impl".into());
            }
            found.push(
                Lower {
                    function_items: &function_items,
                    sizes: &sizes,
                    owner: owner.trim_start_matches('&'),
                    returns: Returns::of(&f.sig),
                    receiver_effects: stateful.then_some(&methods),
                }
                .function(&f.sig, &f.block)?,
            );
        }
    }
    if found.len() != 1 {
        return Err(format!(
            "expected one definition of {selector}, found {}",
            found.len()
        ));
    }
    Ok(found.remove(0))
}

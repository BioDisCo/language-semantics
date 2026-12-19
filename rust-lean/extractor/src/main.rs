//! Extract pure Rust functions from a parsed source file for the Lean evaluator.

mod checked;
mod effects;
mod fold;

use std::{env, fs, process::ExitCode};

use serde_json::{json, Value};
use syn::{
    Attribute, BinOp, Block, Expr, FnArg, ImplItem, Item, Pat, Path, ReturnType, Signature, Stmt,
    Type,
};

type Result<T> = std::result::Result<T, String>;

fn attributes(attrs: &[Attribute]) -> Result<()> {
    if attrs
        .iter()
        .all(|a| a.path().is_ident("doc") || a.path().is_ident("inline"))
    {
        Ok(())
    } else {
        Err("conditional compilation and attribute macros are unsupported".into())
    }
}

fn path(p: &Path) -> Result<String> {
    if p.leading_colon.is_some() || p.segments.iter().any(|s| !s.arguments.is_empty()) {
        return Err("unsupported absolute or generic path".into());
    }
    Ok(p.segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::"))
}

fn binding(pat: &Pat) -> Result<String> {
    if let Pat::Ident(p) = pat {
        if p.by_ref.is_none() && p.mutability.is_none() && p.subpat.is_none() && p.attrs.is_empty()
        {
            return Ok(p.ident.to_string());
        }
    }
    Err("expected an immutable identifier binding".into())
}

fn match_binding(pat: &Pat) -> Result<String> {
    if let Pat::Ident(p) = pat {
        if p.by_ref.is_some() && p.mutability.is_none() && p.subpat.is_none() && p.attrs.is_empty()
        {
            return Ok(p.ident.to_string());
        }
    }
    binding(pat)
}

fn type_name(ty: &Type) -> Option<String> {
    match ty {
        Type::Path(p) if p.qself.is_none() => p.path.get_ident().map(ToString::to_string),
        _ => None,
    }
}

struct Extract<'a> {
    owner: Option<&'a str>,
    checked: bool,
}

impl Extract<'_> {
    fn variant(&self, path: &Path) -> Result<String> {
        if path.leading_colon.is_some()
            || path.segments.len() != 2
            || path.segments.iter().any(|s| !s.arguments.is_empty())
        {
            return Err("expected Type::Variant".into());
        }
        let ty = path.segments[0].ident.to_string();
        let ty = if ty == "Self" {
            self.owner.ok_or("Self outside impl")?
        } else {
            &ty
        };
        Ok(format!("{ty}::{}", path.segments[1].ident))
    }

    fn block(&self, block: &Block) -> Result<Value> {
        let Some((Stmt::Expr(tail, None), statements)) = block.stmts.split_last() else {
            return Err("expected a tail expression".into());
        };
        let mut body = self.expr(tail)?;
        for statement in statements.iter().rev() {
            let Stmt::Local(local) = statement else {
                return Err("expected let binding".into());
            };
            attributes(&local.attrs)?;
            let init = local.init.as_ref().ok_or("uninitialized let")?;
            if init.diverge.is_some() {
                return Err("let-else is unsupported".into());
            }
            body = json!({"letE": {"name": binding(&local.pat)?, "value": self.expr(&init.expr)?, "body": body}});
        }
        Ok(body)
    }

    fn expr(&self, e: &Expr) -> Result<Value> {
        match e {
            Expr::Path(p) if p.qself.is_none() => {
                attributes(&p.attrs)?;
                Ok(
                    json!({"var": {"name": p.path.get_ident().ok_or("expected local name")?.to_string()}}),
                )
            }
            Expr::Paren(p) => {
                attributes(&p.attrs)?;
                self.expr(&p.expr)
            }
            Expr::Block(b) if b.label.is_none() => {
                attributes(&b.attrs)?;
                self.block(&b.block)
            }
            Expr::Unary(u)
                if matches!(u.op, syn::UnOp::Deref(_))
                    && self.owner.is_some()
                    && matches!(&*u.expr, Expr::Path(p) if p.path.is_ident("self")) =>
            {
                attributes(&u.attrs)?;
                self.expr(&u.expr)
            }
            Expr::Binary(b) => {
                attributes(&b.attrs)?;
                let op = match b.op {
                    BinOp::Add(_) => "add",
                    BinOp::Sub(_) => "sub",
                    BinOp::Mul(_) => "mul",
                    BinOp::Div(_) => "div",
                    BinOp::Eq(_) => "equal",
                    _ => return Err("unsupported binary operator".into()),
                };
                Ok(
                    json!({"binary": {"op":op, "left":self.expr(&b.left)?, "right":self.expr(&b.right)?}}),
                )
            }
            Expr::Call(c) if c.args.len() == 1 => {
                attributes(&c.attrs)?;
                let Expr::Path(p) = c.func.as_ref() else {
                    return Err("expected a direct unary function path".into());
                };
                attributes(&p.attrs)?;
                if p.qself.is_some() {
                    return Err("unsupported qualified type in function call".into());
                }
                Ok(json!({"unaryCall": {"name":path(&p.path)?, "value": self.expr(&c.args[0])?}}))
            }
            Expr::MethodCall(m) if m.turbofish.is_none() => {
                attributes(&m.attrs)?;
                let value = self.expr(&m.receiver)?;
                match (m.method.to_string().as_str(), m.args.len()) {
                    ("exp", 0) => Ok(json!({"exp": {"value":value}})),
                    ("ln", 0) => Ok(json!({"ln": {"value":value}})),
                    ("to_bits", 0) => Ok(json!({"bits": {"value":value}})),
                    ("powf", 1) => Ok(
                        json!({"binary": {"op":"pow", "left":value, "right":self.expr(&m.args[0])?}}),
                    ),
                    (name, 1) => Ok(json!({"method": {"name": name, "receiver": value,
                        "argument": self.expr(&m.args[0])?}})),
                    (name, 2) => Ok(json!({"methodTwo": {"name": name, "receiver": value,
                        "first": self.expr(&m.args[0])?, "second": self.expr(&m.args[1])?}})),
                    _ => Err("unsupported method call".into()),
                }
            }
            Expr::Match(m) => {
                attributes(&m.attrs)?;
                let subject = self.expr(&m.expr)?;
                let mut next = json!("noMatch");
                for arm in m.arms.iter().rev() {
                    attributes(&arm.attrs)?;
                    if arm.guard.is_some() {
                        return Err("guards are unsupported".into());
                    }
                    let (tag, fields) = match &arm.pat {
                        Pat::TupleStruct(p) if p.qself.is_none() && p.attrs.is_empty() => {
                            let fields = p
                                .elems
                                .iter()
                                .enumerate()
                                .map(|(i, pat)| Ok((i.to_string(), match_binding(pat)?)))
                                .collect::<Result<Vec<_>>>()?;
                            (self.variant(&p.path)?, fields)
                        }
                        Pat::Struct(p) if p.qself.is_none() && p.attrs.is_empty() => {
                            let mut fields = Vec::new();
                            for f in &p.fields {
                                attributes(&f.attrs)?;
                                let syn::Member::Named(key) = &f.member else {
                                    return Err("expected a named field".into());
                                };
                                fields.push((key.to_string(), match_binding(&f.pat)?));
                            }
                            (self.variant(&p.path)?, fields)
                        }
                        _ => return Err("expected variant with field bindings".into()),
                    };
                    next = json!({"arm": {"subject":subject, "tag":tag, "fields":fields,
                        "body":self.expr(&arm.body)?, "next":next}});
                }
                Ok(next)
            }
            _ => Err("unsupported expression in the selected function".into()),
        }
    }

    fn function(&self, sig: &Signature, block: &Block) -> Result<Value> {
        if sig.asyncness.is_some()
            || sig.unsafety.is_some()
            || sig.abi.is_some()
            || sig.variadic.is_some()
            || sig.generics.where_clause.is_some()
        {
            return Err("unsupported function signature".into());
        }
        let numeric_param = match sig.generics.params.iter().collect::<Vec<_>>().as_slice() {
            [] => None,
            [syn::GenericParam::Type(p)]
                if !self.checked
                    && p.attrs.is_empty()
                    && p.default.is_none()
                    && p.bounds.len() == 1
                    && matches!(p.bounds.first(), Some(syn::TypeParamBound::Trait(t))
                    if t.lifetimes.is_none() && matches!(t.modifier, syn::TraitBoundModifier::None)
                    && t.path.get_ident().is_some()) =>
            {
                Some(p.ident.to_string())
            }
            _ => return Err("unsupported numeric type parameter".into()),
        };
        if self.checked {
            return checked::function(sig, block);
        }
        let numeric = |ty: &Type| {
            type_name(ty).is_some_and(|n| n == "f64" || Some(&n) == numeric_param.as_ref())
        };
        let ReturnType::Type(_, ty) = &sig.output else {
            return Err("expected a return type".into());
        };
        if !numeric(ty) && type_name(ty).as_deref() != Some("bool") {
            return Err("expected f64 or bool result".into());
        }
        let mut params = Vec::new();
        for arg in &sig.inputs {
            match arg {
                FnArg::Receiver(r)
                    if self.owner.is_some()
                        && r.reference.is_some()
                        && r.mutability.is_none()
                        && r.colon_token.is_none() =>
                {
                    attributes(&r.attrs)?;
                    params.push("self".into());
                }
                FnArg::Typed(p) if numeric(&p.ty) => {
                    attributes(&p.attrs)?;
                    params.push(binding(&p.pat)?);
                }
                _ => return Err("expected &self or f64 argument".into()),
            }
        }
        Ok(json!({"params":params, "body":self.block(block)?}))
    }
}

fn extract(source: &str, name: &str, checked: bool) -> Result<Value> {
    let file = syn::parse_file(source).map_err(|e| e.to_string())?;
    attributes(&file.attrs)?;
    let (owner, name) = name
        .split_once("::")
        .map_or((None, name), |(ty, name)| (Some(ty), name));
    let parser = Extract { owner, checked };
    let mut found = Vec::new();
    for item in file.items {
        match item {
            Item::Fn(f) if owner.is_none() && f.sig.ident == name => {
                attributes(&f.attrs)?;
                found.push(parser.function(&f.sig, &f.block)?);
            }
            Item::Impl(i)
                if owner.is_some()
                    && i.trait_.is_none()
                    && type_name(&i.self_ty).as_deref() == owner =>
            {
                for member in i.items {
                    if let ImplItem::Fn(f) = member {
                        if f.sig.ident == name {
                            attributes(&i.attrs)?;
                            attributes(&f.attrs)?;
                            if !i.generics.params.is_empty() || i.generics.where_clause.is_some() {
                                return Err("generic impl".into());
                            }
                            found.push(parser.function(&f.sig, &f.block)?);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if found.len() != 1 {
        return Err(format!(
            "expected one definition of {name}, found {}",
            found.len()
        ));
    }
    found.pop().ok_or_else(|| "missing function".into())
}

fn run() -> Result<()> {
    let mut args = env::args().skip(1);
    let path = args.next().ok_or("expected a Rust source path")?;
    let name = args.next().ok_or("expected a function name")?;
    let source = fs::read_to_string(&path).map_err(|e| format!("{path}: {e}"))?;
    let function = match args.next().as_deref() {
        None => extract(&source, &name, false),
        Some("--checked") => extract(&source, &name, true),
        Some("--pyo3-exports") => {
            effects::exports(&syn::parse_file(&source).map_err(|e| e.to_string())?)
        }
        Some("--effects") => {
            effects::extract(&syn::parse_file(&source).map_err(|e| e.to_string())?)
        }
        Some(mode @ ("--fold" | "--state" | "--pyo3-body" | "--pyo3-state")) => fold::extract(
            &syn::parse_file(&source).map_err(|e| e.to_string())?,
            &name,
            matches!(mode, "--state" | "--pyo3-state"),
            matches!(mode, "--pyo3-body" | "--pyo3-state"),
        ),
        Some(_) => return Err("unknown extraction mode".into()),
    }
    .map_err(|e| format!("{path}: {name}: {e}"))?;
    println!("{function}");
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::extract;

    #[test]
    fn pyo3_state_requires_an_unconditional_method() {
        let extract_state = |source: &str| {
            let file = syn::parse_file(source).expect("fixture parses");
            super::fold::extract(&file, "Buffer::replace", true, true)
        };
        let body =
            "fn replace(&mut self, value: usize) -> Result<(), ()> { self.value = value; Ok(()) }";
        assert!(extract_state(&format!("#[pymethods] impl Buffer {{ {body} }}")).is_ok());
        assert!(extract_state(&format!(
            "#[pymethods] impl Buffer {{ #[cfg(unix)] {body} }}"
        ))
        .is_err());
    }

    #[test]
    fn pyo3_fallible_initializer_scopes_the_pattern_to_its_branch() {
        let lower = |otherwise: &str| {
            let code = format!(
                "#[pymethods] impl Value {{
                    #[allow(non_snake_case)]
                    fn get(&self, py: Python, arg: Option<Item>) -> PyResult<Item> {{
                        let item = if let Some(local) = arg {{
                            let v = local.copy()?;
                            v
                        }} else {{ {otherwise} }};
                        Ok(item)
                    }}
                }}"
            );
            super::fold::extract(
                &syn::parse_file(&code).expect("fixture"),
                "Value::get",
                false,
                true,
            )
        };
        let term = lower("py.get_type::<Item>()")
            .expect("conditional")
            .to_string();
        assert!(term.contains("method_get_type_Item"));
        assert!(term.contains("caseE"));
        assert!(lower("local").is_err());
        assert!(lower("py.get_type::<Item, Another>()").is_err());
    }

    #[test]
    fn discarded_local_method_requires_a_state_transformer() {
        let lower = |binding: &str| {
            let code = format!(
                "fn run(src: Bag, x: Item) -> Bag {{ let {binding} b = src; b.add(x); b }}"
            );
            super::fold::extract(
                &syn::parse_file(&code).expect("fixture"),
                "run",
                false,
                false,
            )
        };
        let term = lower("mut").expect("mutable local").to_string();
        assert!(term.contains("update_add"));
        assert!(lower("").is_err());
    }

    #[test]
    fn fallible_receiver_loops_fail_closed() {
        let file = syn::parse_file(
            "impl Counter {
                fn sum(&mut self, values: &[usize]) -> Result<(), ()> {
                    for &value in values { self.add(value)?; }
                    Ok(())
                }
            }",
        )
        .expect("fixture");
        let error = super::fold::extract(&file, "Counter::sum", true, false)
            .expect_err("an early error would discard the accumulated receiver");
        assert!(error.contains("fallible loops"));
    }

    #[test]
    fn entry_defaults_require_a_pure_nullary_closure() {
        let lower = |fallback: &str| {
            let file = syn::parse_file(&format!(
                "impl Store {{
                    fn record(&mut self, key: String, value: usize) {{
                        self.map.entry(key).or_insert_with({fallback});
                    }}
                }}"
            ))
            .expect("fixture");
            super::fold::extract(&file, "Store::record", true, false)
        };
        assert!(lower("|| value").is_ok());
        assert!(lower("|x| x").is_err());
        assert!(lower("|| { self.count += 1; value }").is_err());
    }

    #[test]
    fn rejects_unmodeled_semantics() {
        for source in [
            "fn f(x: f64) -> f64 { -x }",
            "fn f(x: f64) -> f64 { x.abs() }",
            "fn f(x: f64) -> f64 { let mut y = x; y }",
            "fn f(x: f64) -> f64 { println!(); x }",
            "#[cfg(unix)] fn f(x: f64) -> f64 { x }",
            "fn f(x: f32) -> f64 { x }",
        ] {
            assert!(extract(source, "f", false).is_err(), "{source}");
        }
    }
}

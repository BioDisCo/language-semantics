//! Result-returning control flow with explicit contracts for calls into other code.

use serde_json::{json, Value};
use syn::{BinOp, Block, Expr, FnArg, Member, Path, Signature, Stmt, Type};

use crate::{attributes, binding, type_name, Result};

fn path_name(path: &Path) -> Result<String> {
    if path.leading_colon.is_some() || path.segments.iter().any(|s| !s.arguments.is_empty()) {
        return Err("unsupported qualified or generic path".into());
    }
    Ok(path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::"))
}

fn record(tag: &str) -> Value {
    json!({"record":{"tag":tag}})
}

fn field(init: Value, name: String, value: Value) -> Value {
    json!({"field":{"init":init, "name":name, "value":value}})
}

fn invoke<'a>(name: &str, values: impl Iterator<Item = &'a Expr>) -> Result<Value> {
    let mut args = record("args");
    for (i, value) in values.enumerate() {
        args = field(args, i.to_string(), expr(value)?);
    }
    Ok(json!({"invoke":{"name":name,"args":args}}))
}

fn expr(e: &Expr) -> Result<Value> {
    match e {
        Expr::Path(p) if p.qself.is_none() => {
            attributes(&p.attrs)?;
            Ok(
                json!({"var":{"name": p.path.get_ident().ok_or("expected a local name")?.to_string()}}),
            )
        }
        Expr::Struct(s) if s.qself.is_none() && s.rest.is_none() => {
            attributes(&s.attrs)?;
            let mut value = record(&path_name(&s.path)?);
            for f in &s.fields {
                attributes(&f.attrs)?;
                let Member::Named(name) = &f.member else {
                    return Err("expected named field".into());
                };
                value = field(value, name.to_string(), expr(&f.expr)?);
            }
            Ok(value)
        }
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => {
            attributes(&u.attrs)?;
            Ok(json!({"notE":{"value":expr(&u.expr)?}}))
        }
        Expr::Binary(b) => {
            attributes(&b.attrs)?;
            let op = match b.op {
                BinOp::And(_) => "andE",
                BinOp::Ne(_) => "ne",
                _ => return Err("unsupported checked binary operation".into()),
            };
            Ok(json!({op:{"left":expr(&b.left)?, "right":expr(&b.right)?}}))
        }
        Expr::Try(t) => {
            attributes(&t.attrs)?;
            Ok(json!({"tryE":{"value":expr(&t.expr)?}}))
        }
        Expr::Paren(p) => {
            attributes(&p.attrs)?;
            expr(&p.expr)
        }
        Expr::MethodCall(m) if m.turbofish.is_none() => {
            attributes(&m.attrs)?;
            invoke(
                &format!(".{}", m.method),
                std::iter::once(m.receiver.as_ref()).chain(&m.args),
            )
        }
        Expr::Call(c) => {
            attributes(&c.attrs)?;
            let Expr::Path(p) = c.func.as_ref() else {
                return Err("expected a named callee".into());
            };
            attributes(&p.attrs)?;
            if p.qself.is_some() {
                return Err("qualified self path".into());
            }
            invoke(&path_name(&p.path)?, c.args.iter())
        }
        _ => Err("unsupported checked expression".into()),
    }
}

fn body(block: &Block) -> Result<Value> {
    let Some((Stmt::Expr(tail, None), preceding)) = block.stmts.split_last() else {
        return Err("expected a tail expression".into());
    };
    let mut next = expr(tail)?;
    for stmt in preceding.iter().rev() {
        match stmt {
            Stmt::Local(l) => {
                attributes(&l.attrs)?;
                let init = l.init.as_ref().ok_or("uninitialized let")?;
                if init.diverge.is_some() {
                    return Err("let-else is unsupported".into());
                }
                next = json!({"letE":{"name":binding(&l.pat)?, "value":expr(&init.expr)?, "body":next}});
            }
            Stmt::Expr(Expr::If(i), _) if i.else_branch.is_none() => {
                attributes(&i.attrs)?;
                let [Stmt::Expr(Expr::Return(r), _)] = i.then_branch.stmts.as_slice() else {
                    return Err("expected an early return".into());
                };
                attributes(&r.attrs)?;
                next = json!({"ite":{"test":expr(&i.cond)?, "yes":expr(r.expr.as_ref().ok_or("expected return value")?)?, "no":next}});
            }
            _ => return Err("unsupported checked statement".into()),
        }
    }
    Ok(next)
}

pub(super) fn function(sig: &Signature, block: &Block) -> Result<Value> {
    let syn::ReturnType::Type(_, ty) = &sig.output else {
        return Err("missing result type".into());
    };
    let Type::Path(result) = ty.as_ref() else {
        return Err("expected Result or a result alias".into());
    };
    if !result
        .path
        .segments
        .last()
        .is_some_and(|s| s.ident.to_string().ends_with("Result"))
    {
        return Err("expected Result or a result alias".into());
    }
    let mut params = Vec::new();
    for arg in &sig.inputs {
        match arg {
            FnArg::Receiver(r) if r.reference.is_some() && r.colon_token.is_none() => {
                attributes(&r.attrs)?;
                params.push("self".into());
            }
            FnArg::Typed(p)
                if type_name(&p.ty).is_some()
                    || matches!(p.ty.as_ref(), Type::Reference(r) if r.mutability.is_none() && type_name(&r.elem).is_some()) =>
            {
                attributes(&p.attrs)?;
                params.push(binding(&p.pat)?);
            }
            _ => return Err("unsupported checked argument".into()),
        }
    }
    Ok(json!({"params":params,"body":body(block)?}))
}

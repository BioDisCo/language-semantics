//! Source-level effects of function bodies before macro expansion.
//! A write to a binding is separate from changing the object it points at.
use serde_json::{json, Value};
use syn::visit::{self, Visit};
use syn::{Attribute, BinOp, Block, Expr, ImplItem, Item, Member, TraitItem, Type};

use crate::Result;

#[derive(Default)]
struct Effects {
    writes: Vec<String>,
    calls: Vec<String>,
    unsafe_blocks: usize,
}

impl Effects {
    fn target(&mut self, place: &Expr) {
        match place {
            Expr::Field(f) => {
                if let Member::Named(field) = &f.member {
                    self.writes.push(field.to_string());
                }
            }
            Expr::Group(g) => self.target(&g.expr),
            Expr::Paren(p) => self.target(&p.expr),
            Expr::Array(a) => a.elems.iter().for_each(|e| self.target(e)),
            Expr::Tuple(t) => t.elems.iter().for_each(|e| self.target(e)),
            Expr::Struct(s) => s.fields.iter().for_each(|f| self.target(&f.expr)),
            Expr::Call(c) => c.args.iter().for_each(|e| self.target(e)),
            _ => {}
        }
    }
}

impl<'a> Visit<'a> for Effects {
    fn visit_expr_assign(&mut self, node: &'a syn::ExprAssign) {
        self.target(&node.left);
        visit::visit_expr_assign(self, node);
    }
    fn visit_expr_binary(&mut self, node: &'a syn::ExprBinary) {
        if matches!(
            node.op,
            BinOp::AddAssign(_)
                | BinOp::SubAssign(_)
                | BinOp::MulAssign(_)
                | BinOp::DivAssign(_)
                | BinOp::RemAssign(_)
                | BinOp::BitXorAssign(_)
                | BinOp::BitAndAssign(_)
                | BinOp::BitOrAssign(_)
                | BinOp::ShlAssign(_)
                | BinOp::ShrAssign(_)
        ) {
            self.target(&node.left);
        }
        visit::visit_expr_binary(self, node);
    }
    fn visit_expr_method_call(&mut self, node: &'a syn::ExprMethodCall) {
        self.calls.push(node.method.to_string());
        visit::visit_expr_method_call(self, node);
    }
    fn visit_expr_unsafe(&mut self, node: &'a syn::ExprUnsafe) {
        self.unsafe_blocks += 1;
        visit::visit_expr_unsafe(self, node);
    }
}

fn describe(owner: &str, sig: &syn::Signature, block: &Block, exposed: bool) -> Value {
    let mut effects = Effects::default();
    effects.visit_block(block);
    let name = if owner.is_empty() {
        sig.ident.to_string()
    } else {
        format!("{owner}::{}", sig.ident)
    };
    json!({"name":name, "writes":effects.writes,"calls":effects.calls,"exposed":exposed,
        "unchecked": effects.unsafe_blocks + usize::from(sig.unsafety.is_some())})
}

fn testing(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("test")
            || (a.path().is_ident("cfg")
                && a.parse_args::<syn::Ident>().is_ok_and(|id| id == "test"))
    })
}

fn owner(ty: &Type) -> Result<String> {
    match ty {
        Type::Reference(r) => Ok(format!("&{}", owner(&r.elem)?)),
        Type::Path(p) => Ok(p
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::")),
        _ => Err("unsupported impl owner in effects".into()),
    }
}

pub(super) fn extract(file: &syn::File) -> Result<Value> {
    let mut rows = Vec::new();
    for item in &file.items {
        match item {
            Item::Fn(f) if !testing(&f.attrs) => rows.push(describe("", &f.sig, &f.block, false)),
            Item::Impl(i) if !testing(&i.attrs) => {
                let mut prefix = owner(&i.self_ty)?;
                if let Some((_, tr, _)) = &i.trait_ {
                    prefix.push_str("::");
                    prefix.push_str(
                        &tr.segments
                            .iter()
                            .map(|s| s.ident.to_string())
                            .collect::<Vec<_>>()
                            .join("::"),
                    );
                }
                let exposed = i.attrs.iter().any(|a| a.path().is_ident("pymethods"));
                for child in &i.items {
                    if let ImplItem::Fn(f) = child {
                        if !testing(&f.attrs) {
                            rows.push(describe(&prefix, &f.sig, &f.block, exposed));
                        }
                    }
                }
            }
            Item::Trait(t) if !testing(&t.attrs) => {
                for child in &t.items {
                    if let TraitItem::Fn(f) = child {
                        if let Some(body) = &f.default {
                            rows.push(describe(&t.ident.to_string(), &f.sig, body, false));
                        }
                    }
                }
            }
            Item::Mod(m) if m.content.is_some() && !testing(&m.attrs) => {
                return Err("select source files without inline production modules".into())
            }
            _ => {}
        }
    }
    Ok(Value::Array(rows))
}

fn string_option(attrs: &[Attribute], attr: &str, key: &str) -> Result<Option<String>> {
    let mut found = None;
    for a in attrs.iter().filter(|a| a.path().is_ident(attr)) {
        if matches!(a.meta, syn::Meta::Path(_)) {
            continue;
        }
        let options = a
            .parse_args_with(
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
            )
            .map_err(|e| e.to_string())?;
        for entry in options {
            if !entry.path().is_ident(key) {
                continue;
            }
            let syn::Meta::NameValue(pair) = entry else {
                return Err("missing binding name".into());
            };
            let Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(name),
                ..
            }) = pair.value
            else {
                return Err("expected literal binding name".into());
            };
            if found.replace(name.value()).is_some() {
                return Err("duplicate binding name".into());
            }
        }
    }
    Ok(found)
}

/// Collect the ordinary argument slots of an instance method. Python<'_>
/// is injected by PyO3 and the receiver can be a Bound or PyRef argument.
fn instance_inputs(method: &syn::ImplItemFn) -> Option<Vec<String>> {
    if method.attrs.iter().any(|a| {
        [
            "new",
            "staticmethod",
            "classmethod",
            "getter",
            "setter",
            "classattr",
        ]
        .iter()
        .any(|key| a.path().is_ident(key))
    }) {
        return None;
    }
    let mut args = method.sig.inputs.iter();
    match args.next()? {
        syn::FnArg::Receiver(_) => {}
        syn::FnArg::Typed(receiver) => {
            let ty = match receiver.ty.as_ref() {
                Type::Reference(r) => r.elem.as_ref(),
                ty => ty,
            };
            let Type::Path(path) = ty else { return None };
            let last = path.path.segments.last()?;
            if !["Bound", "PyRef", "PyRefMut"]
                .iter()
                .any(|k| last.ident == k)
            {
                return None;
            }
            let syn::PathArguments::AngleBracketed(params) = &last.arguments else {
                return None;
            };
            if !params.args.iter().any(|arg| {
                matches!(arg,
                syn::GenericArgument::Type(Type::Path(t)) if t.path.is_ident("Self"))
            }) {
                return None;
            }
        }
    }
    let mut names = Vec::new();
    for input in args {
        let syn::FnArg::Typed(arg) = input else {
            return None;
        };
        if matches!(&*arg.ty, Type::Path(p)
            if p.path.segments.last().is_some_and(|s| s.ident == "Python"))
        {
            continue;
        }
        let syn::Pat::Ident(p) = &*arg.pat else {
            return None;
        };
        names.push(p.ident.to_string());
    }
    Some(names)
}

/// Explicit Python names and unconditional module registration calls.
pub(super) fn exports(file: &syn::File) -> Result<Value> {
    let mut rows = Vec::new();
    for item in &file.items {
        match item {
            Item::Struct(t) if t.attrs.iter().any(|a| a.path().is_ident("pyclass")) => {
                let name = t.ident.to_string();
                let class =
                    string_option(&t.attrs, "pyclass", "name")?.unwrap_or_else(|| name.clone());
                let module = string_option(&t.attrs, "pyclass", "module")?.unwrap_or_default();
                rows.push(json!(["class", name, module, class]));
            }
            Item::Impl(i) if i.attrs.iter().any(|a| a.path().is_ident("pymethods")) => {
                let name = owner(&i.self_ty)?;
                for child in &i.items {
                    let ImplItem::Fn(f) = child else { continue };
                    if testing(&f.attrs) {
                        continue;
                    }
                    let method = f.sig.ident.to_string();
                    let exposed = if f.attrs.iter().any(|a| a.path().is_ident("new")) {
                        "__new__".to_string()
                    } else {
                        string_option(&f.attrs, "pyo3", "name")?.unwrap_or_else(|| method.clone())
                    };
                    rows.push(json!(["method", name, method, exposed]));
                    if let Some(args) = instance_inputs(f) {
                        let mut row = vec!["inputs".to_owned(), name.clone(), method];
                        row.extend(args);
                        rows.push(json!(row));
                    }
                }
            }
            Item::Fn(f) if f.attrs.iter().any(|a| a.path().is_ident("pymodule")) => {
                let module = f.sig.ident.to_string();
                for s in &f.block.stmts {
                    let syn::Stmt::Expr(Expr::Try(t), Some(_)) = s else {
                        continue;
                    };
                    let Expr::MethodCall(m) = &*t.expr else {
                        continue;
                    };
                    let Expr::Path(receiver) = &*m.receiver else {
                        continue;
                    };
                    let object = crate::path(&receiver.path)?;
                    if m.method == "add_class" && m.args.is_empty() {
                        let Some(args) = &m.turbofish else { continue };
                        let Some(syn::GenericArgument::Type(ty)) = args.args.first() else {
                            continue;
                        };
                        rows.push(json!(["register", module, object, owner(ty)?]));
                    } else if m.method == "add" && m.args.len() == 2 {
                        let Expr::Lit(syn::ExprLit {
                            lit: syn::Lit::Str(key),
                            ..
                        }) = &m.args[0]
                        else {
                            continue;
                        };
                        let Expr::MethodCall(value) = &m.args[1] else {
                            continue;
                        };
                        if value.method != "get_type" {
                            continue;
                        }
                        let Some(args) = &value.turbofish else {
                            continue;
                        };
                        let Some(syn::GenericArgument::Type(ty)) = args.args.first() else {
                            continue;
                        };
                        rows.push(json!([
                            "exception",
                            module,
                            object,
                            key.value(),
                            owner(ty)?
                        ]));
                    }
                }
            }
            _ => {}
        }
    }
    Ok(Value::Array(rows))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn pyo3_names_are_taken_from_attributes() {
        let file = syn::parse_file(
            r#"
            #[pyclass(module = "a", name = "Item")] struct T;
            #[pymethods] impl T { #[pyo3(name = "f")] fn fun(slf: &Bound<'_, Self>, py: Python<'_>, x: i32) {} }
            #[pymodule] fn a(m: &M) -> R { m.add_class::<T>()?; Ok(()) }
        "#,
        )
        .expect("fixture");
        assert_eq!(
            exports(&file),
            Ok(json!([
                ["class", "T", "a", "Item"],
                ["method", "T", "fun", "f"],
                ["inputs", "T", "fun", "x"],
                ["register", "a", "m", "T"]
            ]))
        );
    }
}

//! Resolve private delivery equations against function-local parameter
//! binders and nominal field paths. Field coordinates never cross the ABI.
use super::*;
use crate::{frontend::parser::protocol::Delivery, predicate_logic::delivery::Equation};

struct Shape<'a> {
    params: Vec<Vec<&'a HirField>>,
    result: Vec<(Vec<&'a str>, &'a HirField)>,
}
impl<'a> Shape<'a> {
    fn new(
        types: &'a [HirTypeDefinition],
        fields: &'a [HirField],
        f: &HirFunction,
    ) -> Option<Self> {
        if f.visibility != HirVisibility::Public
            || !f.generic_parameters.is_empty()
            || f.body.is_none()
        {
            return None;
        }
        let fields_of = |ty: HirTypeId, opaque| {
            let d = types.get(ty.index())?;
            let HirTypeKind::Struct { fields: ids } = &d.kind else {
                return None;
            };
            if d.opaque != opaque || ids.is_empty() {
                return None;
            }
            ids.iter()
                .map(|id| fields.get(id.index()).filter(|x| x.owner == ty))
                .collect::<Option<Vec<_>>>()
        };
        let leaves = |ty| {
            let group = fields_of(ty, Some(f.module))?;
            group
                .iter()
                .all(|x| {
                    matches!(
                        types.get(x.ty.index()).map(|t| &t.kind),
                        Some(HirTypeKind::Own { .. })
                    )
                })
                .then_some(group)
        };
        let params = f
            .signature
            .parameters
            .iter()
            .copied()
            .map(leaves)
            .collect::<Option<Vec<_>>>()?;
        let ty = f.signature.return_type;
        let mut result = vec![];
        if let Some(group) = leaves(ty) {
            for field in group {
                result.push((vec![field.name.as_str()], field));
            }
        } else {
            for item in fields_of(ty, None)? {
                for field in leaves(item.ty)? {
                    result.push((vec![item.name.as_str(), field.name.as_str()], field));
                }
            }
        }
        (!params.is_empty() && result.len() <= crate::predicate_logic::MAX_PREDICATE_PARAMETERS)
            .then_some(Self { params, result })
    }

    fn typed(&self, eq: &Equation) -> bool {
        let mut used = BTreeSet::new();
        self.result.len() == eq.sources.len()
            && self
                .result
                .iter()
                .zip(&eq.sources)
                .all(|((_, out), &(i, j))| {
                    used.insert((i, j))
                        && self
                            .params
                            .get(i)
                            .and_then(|p| p.get(j))
                            .is_some_and(|x| x.ty == out.ty)
                })
    }
}

pub(super) fn declare(
    t: &mut HirProgramTables,
    module: HirModuleId,
    d: &Delivery,
) -> Result<(), FrontendFailure> {
    let bad = || {
        FrontendFailure::elaboration(
            d.span,
            "expected distinct owner paths covering every result leaf of a public package operation",
        )
    };
    let f = t
        .functions
        .iter()
        .find(|f| f.module == module && f.name == d.function)
        .ok_or_else(bad)?;
    let shape = Shape::new(&t.types, &t.fields, f).ok_or_else(bad)?;
    let body = f.body().ok_or_else(bad)?;
    let mut equations = BTreeMap::new();
    for (path, param, name) in &d.equations {
        let out = shape
            .result
            .iter()
            .position(|(p, _)| p == path)
            .ok_or_else(bad)?;
        let i = body
            .parameters
            .iter()
            .position(|id| body.locals[id.index()].name == *param)
            .ok_or_else(bad)?;
        let j = shape.params[i]
            .iter()
            .position(|x| x.name == *name)
            .ok_or_else(bad)?;
        if equations.insert(out, (i, j)).is_some() {
            return Err(bad());
        }
    }
    let eq = Equation {
        sources: equations.into_values().collect(),
    };
    if !shape.typed(&eq) || t.specs.deliveries.insert(f.id, eq).is_some() {
        return Err(bad());
    }
    Ok(())
}

pub(super) fn validate(h: &HirProgram) -> bool {
    h.specs().deliveries.iter().all(|(&id, eq)| {
        h.function_by_id(id)
            .and_then(|f| Shape::new(h.types(), h.fields(), f))
            .is_some_and(|s| s.typed(eq))
    })
}

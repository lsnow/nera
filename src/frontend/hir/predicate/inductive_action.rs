//! Independent HIR actual-source checks. Statement validation separately checks
//! lexical visibility, exact used-local lists and the unique action occurrence.
use super::*;
pub(super) fn valid(program: &HirProgram, action: &HirPredicateAction) -> bool {
    let HirPredicateActionKind::Inductive(request) = &action.kind else {
        return false;
    };
    if action.witnesses != Default::default() {
        return false;
    }
    if !request.valid_helper(
        &program.specs().helpers,
        action.predicate.get(),
        program
            .predicate(action.predicate)
            .map_or(u32::MAX, |p| p.module.get()),
    ) {
        return false;
    }
    let Some(crate::PredicateBody::Inductive(body)) = program
        .predicate(action.predicate)
        .and_then(|p| p.representation.as_ref())
    else {
        return false;
    };
    let Some(locals) = program
        .function_by_id(action.function)
        .and_then(|f| f.body())
        .map(|b| &b.locals)
    else {
        return false;
    };
    let kind = |id: HirLocalId| {
        locals
            .get(id.index())
            .filter(|l| l.id == id)
            .and_then(|l| program.type_kind(l.ty))
    };
    if !request.opened.iter().all(|input| {
        let Some(source) = program.specs().predicate_actions.get(input.action as usize) else {
            return false;
        };
        let HirPredicateActionKind::Inductive(open) = &source.kind else {
            return false;
        };
        source.id == input.action
            && source.id < action.id
            && source.function == action.function
            && source.scope == action.scope
            && source.predicate == action.predicate
            && open.holder == input.holder
            && open.parameters == request.parameters
            && open.unfold_branch() == Some(input.branch)
    }) {
        return false;
    }
    request.valid(body,
        |id,ty| {
            use crate::predicate_logic::LogicType as L;
            matches!((ty,kind(id)),
                (L::Address(p),Some(HirTypeKind::RawPointer {pointee,..} | HirTypeKind::Own {pointee} | HirTypeKind::Reference {pointee,..})) if p == *pointee)
            || matches!((ty,kind(id)),
                (L::U64,Some(HirTypeKind::Integer(HirIntegerType::U64)))
                | (L::Usize,Some(HirTypeKind::Integer(HirIntegerType::Usize)))
                | (L::Bool,Some(HirTypeKind::Bool)))
        },
        |id,pointee,root| id == root && matches!(kind(id),Some(HirTypeKind::Own {pointee:p} | HirTypeKind::Reference {pointee:p, mutability:HirMutability::Mutable,..}) if *p == pointee),
    )
}

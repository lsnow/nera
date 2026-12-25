//! Independent HIR actual-source checks. Statement validation separately checks
//! lexical visibility, exact used-local lists and the unique action occurrence.
use super::*;
pub(super) fn valid(program: &HirProgram, action: &HirPredicateAction) -> bool {
    if action.witnesses != Default::default() {
        return false;
    }
    let Some(declaration) = program.predicate(action.predicate) else {
        return false;
    };
    let Some(crate::PredicateBody::Inductive(body)) = declaration.representation.as_ref() else {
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
    let module = declaration.module;
    if let HirPredicateActionKind::Compose {
        head,
        arguments,
        positions,
        ..
    } = &action.kind
    {
        let Ok(shapes) = body.validate_positions(
            &super::inductive_schema::Schema { program, module },
            &mut Default::default(),
            false,
        ) else {
            return false;
        };
        let owner =
            |id| matches!(kind(id),Some(HirTypeKind::Own{pointee}) if *pointee==shapes[0].pointee);
        let typed = arguments.iter().zip(&body.parameters).all(|(id,p)| {
            let crate::predicate_logic::LogicType::Address(t)=p.ty else {return false};
            matches!(kind(*id),Some(HirTypeKind::Own{pointee}|HirTypeKind::RawPointer{pointee,..}) if t==*pointee)
        });
        return shapes.len() > 1
            && positions.len() == shapes.len()
            && owner(*head)
            && shapes
                .iter()
                .zip(positions)
                .all(|(s, (field, child))| s.child_field == *field && child.is_none_or(owner))
            && arguments.get(shapes[0].root as usize) == Some(head)
            && arguments.len() == body.parameters.len()
            && typed;
    }
    let HirPredicateActionKind::Inductive(request) = &action.kind else {
        return false;
    };
    if body.step.children.len() > 1
        && !(request.position_base()
            && matches!(
                body.step.owns.as_slice(),
                [crate::predicate_logic::inductive::InductiveTerm::Parameter(
                    0
                )]
            )
            && request
                .parameters
                .first()
                .is_some_and(|p| p.get() == request.holder)
            && request
                .parameters
                .iter()
                .all(|&p| matches!(kind(p), Some(HirTypeKind::RawPointer { .. }))))
    {
        return false;
    }
    if body.step.children.is_empty()
        || !request.valid_helper(
            &program.specs().helpers,
            action.predicate.get(),
            module.get(),
        )
    {
        return false;
    }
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

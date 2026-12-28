//! Recover call demands from the actual ABI and frozen CFG, without a
//! proof, a proposed rule, or an assumed incoming logical heap.
use super::*;
use crate::verifier::{
    AbstractProvenance, LoanActivity, PermissionAuthority, PermissionAvailability,
    VerifierFindingSite,
    algebra::physical::{direct_binding, direct_product},
    summary::{CallSummaryOutcome, CallSummaryUse},
};
use VirInstruction as I;
use trace::{Layout, Rows};
mod walk;
pub(super) use walk::recover;

/// A shape, not a capability. Frame words come from initialized storage and
/// proved writes. The separate linear replay establishes all ownership facts.
#[derive(Clone, Default)]
struct Frame {
    rows: Rows,
    managers: BTreeMap<Id, Place>,
    fragments: BTreeSet<VirValueId>,
    spent: BTreeSet<VirValueId>,
    loan: Option<Loan>,
}
#[derive(Clone, Copy)]
struct Loan {
    id: crate::VirLoanId,
    ptr: VirValueId,
    permission: VirValueId,
    returned: bool,
}
impl Frame {
    fn emit(
        &mut self,
        g: &mut Graph,
        site: Site,
        action: Action,
        effect: Effect,
        b: &mut LogicBudget,
    ) -> Result<(), E> {
        charge(b, 1 + self.rows.len() * 2)?;
        let before = self.rows.clone();
        match effect {
            Effect::Write { id, word, .. } => {
                self.rows.get_mut(&id).ok_or(E::Schema)?.words[0] = word
            }
            Effect::Free(id) => {
                self.rows.remove(&id).ok_or(E::Schema)?;
            }
            _ => (),
        }
        g.events.push(Event {
            site,
            before,
            after: Some(self.rows.clone()),
            effect,
        });
        g.objectives.push(Objective { site, action });
        Ok(())
    }
    fn use_at(&self, inst: &I, index: usize) -> Result<(), E> {
        let mut illegal = false;
        inst.visit_operands(|v| {
            illegal |= self.spent.contains(&v)
                || (!matches!(inst, I::Call { .. }) && self.fragments.contains(&v))
        });
        if illegal {
            return Err(E::Step {
                index,
                reason: R::Stale,
            });
        }
        Ok(())
    }
}
struct Call<'a> {
    site: Site,
    unit: &'a VirUnit,
    p: &'a Declaration,
    op: &'a Contract,
    abi: &'a VirAbiSignature,
    args: &'a [VirValueId],
    results: &'a [VirValue],
    before: &'a ResourceState,
    after: &'a ResourceState,
}
impl Call<'_> {
    fn argument(&self, role: Role) -> Option<VirValueId> {
        let arg = self.abi.parameters().get(self.op.at(role)?)?;
        self.args
            .get(*arg.parameter_slots().first()? as usize)
            .copied()
    }
    fn binding(&self, role: Role) -> Result<PredicateBinding, E> {
        let a = &self.abi.parameters()[self.op.at(role).ok_or(E::Schema)?];
        let [ptr, perm] = a.parameter_slots() else {
            return Err(E::Schema);
        };
        Ok(PredicateBinding {
            pointer: self.args[*ptr as usize],
            permission: self.args[*perm as usize],
        })
    }
    fn returned(&self, id: Id) -> Result<(), E> {
        let [ptr, perm] = self.results else {
            return Err(E::Schema);
        };
        let out = PredicateBinding {
            pointer: ptr.id,
            permission: perm.id,
        };
        if direct_binding(self.after, &self.unit.memory, self.p.owner, out)? != id {
            return Err(E::Unsupported);
        }
        Ok(())
    }
    fn loan(&self, role: Role, pending: &mut Option<Loan>) -> Result<Id, E> {
        let x = self.binding(role)?;
        let (Some(AbstractValue::Pointer(ptr)), Some(AbstractValue::Permission(perm))) = (
            self.before.value(x.pointer),
            self.before.value(x.permission),
        ) else {
            return Err(E::Schema);
        };
        let (AbstractProvenance::Known(id), PermissionAuthority::Loan(key)) =
            (ptr.provenance(), perm.authority())
        else {
            return Err(E::Unsupported);
        };
        let active = pending.as_mut().ok_or(E::Unsupported)?;
        let [_, returned] = self.results else {
            return Err(E::Schema);
        };
        if active.id != key
            || active.returned
            || active.ptr != x.pointer
            || active.permission != x.permission
        {
            return Err(E::Unsupported);
        }
        active.permission = returned.id;
        active.returned = true;
        let loan = self.before.loan(key).ok_or(E::Unsupported)?;
        if loan.activity() != LoanActivity::Active
            || loan.kind() != crate::VirLoanKind::Mutable
            || !loan.has_value_authority(x.permission)
            || ptr.offset_bytes().exact_value() != Some(0)
            || ptr.memory_access() != Some(self.p.owner)
            || perm.provenance() != ptr.provenance()
            || perm.availability() != PermissionAvailability::Available
        {
            return Err(E::Unsupported);
        }
        Ok(id)
    }
    fn append(&self, t: &mut Frame, g: &mut Graph, b: &mut LogicBudget) -> Result<(), E> {
        use Role::*;
        let index = g.events.len();
        let fail = |reason| E::Step { index, reason };
        let out = self.results.first().ok_or(E::Schema)?.id;
        let into = Place(out.get());
        let consumed = self.argument(Fragment);
        if self
            .args
            .iter()
            .any(|a| t.fragments.contains(a) && Some(*a) != consumed)
        {
            return Err(fail(R::Occupied));
        }
        let fragment = if let Some(x) = consumed {
            if !t.fragments.remove(&x) {
                return Err(fail(R::Missing));
            }
            t.spent.insert(x);
            Some(Place(x.get()))
        } else {
            None
        };
        if self.op.produces(Fragment) && !t.fragments.insert(out) {
            return Err(fail(R::Occupied));
        }
        let (action, effect) = if self.op.at(Original).is_some() || self.op.produces(Original) {
            let seal = self.op.at(Original).is_some();
            let binding = self.binding(if seal { Original } else { Empty })?;
            let id = direct_binding(self.before, &self.unit.memory, self.p.owner, binding)?;
            self.returned(id)?;
            t.rows.get_mut(&id).ok_or(fail(R::Owner))?.binding = binding;
            if seal {
                let action = match id {
                    Id::VirAllocationSite(allocation) => Action::Pack { allocation, into },
                    Id::SummaryInstance { .. } if self.p.has_factory() => {
                        Action::PackReturned { owner: id, into }
                    }
                    _ => return Err(fail(R::Owner)),
                };
                if t.managers.insert(id, into).is_some() {
                    return Err(fail(R::Occupied));
                }
                (action, Effect::Boundary)
            } else {
                let manager = t.managers.remove(&id).ok_or(fail(R::Authority))?;
                (Action::Unpack { manager }, Effect::Boundary)
            }
        } else if self.op.at(Empty).is_some() || self.op.at(Registered).is_some() {
            let insert = self.op.at(Empty).is_some();
            let id = self.loan(if insert { Empty } else { Registered }, &mut t.loan)?;
            let manager = *t.managers.get(&id).ok_or(fail(R::Authority))?;
            let action = match fragment {
                Some(from) => Action::Recall {
                    manager,
                    index: 0,
                    from,
                },
                None => Action::Issue {
                    manager,
                    index: 0,
                    into,
                },
            };
            (
                action,
                Effect::Write {
                    id,
                    index: 0,
                    word: self.p.words[usize::from(insert)],
                },
            )
        } else {
            (
                Action::Pass {
                    from: fragment.ok_or(fail(R::Missing))?,
                    to: into,
                },
                Effect::Boundary,
            )
        };
        t.emit(g, self.site, action, effect, b)
    }
}

struct Instruction<'a> {
    site: Site,
    inst: &'a I,
    before: &'a ResourceState,
    after: &'a ResourceState,
    calls: &'a [CallSummaryUse],
}
struct Body<'a, 'u> {
    program: &'a ResolvedVirUnit<'u>,
    checks: &'a Checks,
    p: &'a Declaration,
    layout: Layout,
    uses: BTreeMap<(VirLocation, usize), Vec<&'a CallSummaryUse>>,
    allocations: BTreeSet<Id>,
    started: bool,
}
impl Body<'_, '_> {
    fn step(
        &mut self,
        raw: Instruction<'_>,
        t: &mut Frame,
        g: &mut Graph,
        b: &mut LogicBudget,
    ) -> Result<(), E> {
        let Instruction {
            site,
            inst,
            before,
            after,
            calls,
        } = raw;
        let unit = self.program.as_unit();
        let p = self.p;
        let index = g.events.len();
        let fail = |reason| E::Step { index, reason };
        t.use_at(inst, index)?;
        if !matches!(inst, I::Call { .. }) && !calls.is_empty() {
            return Err(fail(R::Site));
        }
        // Do not search across another borrow, effect, or unrelated call.
        if let Some(loan) = t.loan
            && !matches!(
                (loan.returned, inst),
                (false, I::Call { .. } | I::Constant { .. }) | (true, I::LoanEnd { .. })
            )
        {
            return Err(fail(R::Effect));
        }
        match inst {
            I::LoanBegin {
                effect,
                reference_result,
                permission_result,
            } if effect.kind == crate::VirLoanKind::Mutable && self.started => {
                t.loan = Some(Loan {
                    id: effect.loan,
                    ptr: reference_result.id,
                    permission: permission_result.id,
                    returned: false,
                });
            }
            I::LoanEnd { effect } => {
                let loan = t.loan.take().ok_or(fail(R::Effect))?;
                if !loan.returned
                    || loan.id != effect.loan
                    || loan.ptr != effect.source_pointer
                    || loan.permission != effect.source_permission
                {
                    return Err(fail(R::Effect));
                }
            }
            I::Constant { .. }
            | I::PermissionMove { .. }
            | I::Compare { .. }
            | I::WordAdd { .. } => (),
            I::FieldAddress { .. } | I::Load { .. } if t.managers.is_empty() => (),
            I::Allocate {
                pointer_result,
                element,
                ..
            } if !self.started && !p.has_factory() && *element == p.owner => {
                self.allocations
                    .insert(Id::vir_allocation_site(pointer_result.id));
            }
            I::Initialize { .. } | I::Store { .. } if !self.started && !p.has_factory() => {
                let w = source::write(inst, site, before, after)?.ok_or(E::Schema)?;
                g.prefix.objectives.push(ir::Objective {
                    site,
                    claim: Claim::Write(Box::new(w)),
                });
            }
            I::Call {
                target,
                arguments,
                results,
            } => {
                let called = self
                    .program
                    .runtime()
                    .call_target_id(target)
                    .ok_or(E::Schema)?;
                charge(b, p.operations.len() + arguments.len())?;
                let op = p
                    .operations
                    .iter()
                    .find(|x| x.function == called)
                    .ok_or(E::Unsupported)?;
                let [call] = calls else {
                    return Err(fail(R::Site));
                };
                let obs = &call.observation;
                let history = self
                    .uses
                    .get(&(site.location, site.case))
                    .ok_or(fail(R::Site))?;
                charge(b, history.len() + obs.worlds.len())?;
                if obs.finding.map(|x| x.site())
                    != Some(VerifierFindingSite::Runtime(site.location))
                    || call.outcome != CallSummaryOutcome::Applied
                    || Some(obs.instance_site) != site.instance
                    || obs.case_ordinal != site.case
                    || obs.worlds.is_empty()
                    || obs.mapping_loss.is_some()
                    || obs.dependency.as_ref() != Some(&self.checks[&called].summary().binding)
                    || obs
                        .arguments
                        .iter()
                        .map(|x| x.0)
                        .ne(arguments.iter().copied())
                    || !history.contains(&call)
                {
                    return Err(fail(R::Site));
                }
                if op.requires.is_empty() {
                    let [ptr, perm] = results.as_slice() else {
                        return Err(E::Schema);
                    };
                    let id = direct_binding(
                        after,
                        &unit.memory,
                        p.owner,
                        PredicateBinding {
                            pointer: ptr.id,
                            permission: perm.id,
                        },
                    )?;
                    if self.started
                        || !matches!(id,Id::SummaryInstance{call_site,..} if Some(call_site)==site.instance)
                        || before.allocation(id).is_some()
                        || !self.allocations.insert(id)
                    {
                        return Err(fail(R::Owner));
                    }
                    return Ok(());
                }
                if !self.started {
                    let product = direct_product(before, &unit.memory, p.owner, b)?;
                    if p.has_factory() {
                        // Only proved factories may precede the first seal. The
                        // scalar summary need not expose their private encoding.
                        for (&id, owner) in &product.owners {
                            let algebra::Carrier::Direct(binding) = owner.carrier else {
                                return Err(fail(R::Owner));
                            };
                            t.rows.insert(
                                id,
                                trace::Row {
                                    binding,
                                    words: vec![p.words[0]],
                                },
                            );
                        }
                    } else {
                        t.rows = self.layout.rows(before, &product, b)?;
                    }
                    if t.rows.keys().ne(self.allocations.iter()) {
                        return Err(E::Unsupported);
                    }
                    self.started = true;
                }
                Call {
                    site,
                    unit,
                    p,
                    op,
                    abi: target.abi.as_ref().ok_or(E::Schema)?,
                    args: arguments,
                    results,
                    before,
                    after,
                }
                .append(t, g, b)?;
                if t.loan.is_some_and(|l| !l.returned) {
                    return Err(fail(R::Effect));
                }
            }
            I::Free {
                pointer,
                permission,
            } if self.started => {
                let binding = PredicateBinding {
                    pointer: *pointer,
                    permission: *permission,
                };
                let id = direct_binding(before, &unit.memory, p.owner, binding)?;
                t.rows.get_mut(&id).ok_or(E::Schema)?.binding = binding;
                t.emit(g, site, Action::Free, Effect::Free(id), b)?;
            }
            _ => return Err(fail(R::Effect)),
        }
        Ok(())
    }
}

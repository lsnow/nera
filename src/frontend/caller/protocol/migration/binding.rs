//! Translate a joint delivery to local proof bindings. The bindings name
//! whole resources; neither their indices nor the buffers are leaf owners.
use super::*;
use public::Buffer;

#[derive(Debug, PartialEq, Eq)]
pub(in crate::frontend::caller) struct BindingPlan {
    pub inputs: Vec<usize>,
    pub result: ResultBinding,
}

#[derive(Debug, PartialEq, Eq)]
pub(in crate::frontend::caller) enum ResultBinding {
    Single(usize),
    Fields(usize),
    Word,
}

impl Imports {
    pub(super) fn binding_plan(
        &self,
        op: &Operation,
        f: &InterfaceFunction,
        flows: &[Flow],
        declarations: &ModuleContracts,
    ) -> Option<BindingPlan> {
        if op.computation.is_some() || op.inputs.len() != f.parameters.len() {
            return None;
        }
        let mut inputs = Vec::new();
        let mut buffers = Vec::new();
        for (parameter, ty) in f.parameters.iter().enumerate() {
            let r = op.inputs.get(&parameter)?;
            match (r, ty) {
                (Resource::Package(k), Ty::Nominal(t))
                    if k == t && declarations.packages.contains(k) =>
                {
                    buffers.push(Buffer::Argument {
                        parameter,
                        ty: t.clone(),
                    })
                }
                (Resource::Tree(k), Ty::Own(t))
                    if declarations.trees.contains(k) && matches!(&**t,Ty::Nominal(n) if n==k) => {}
                _ => return None,
            }
            inputs.push(self.resource(r)?);
        }
        let result = match (flows, &f.result) {
            ([Flow::Release(0)], Ty::Integer(I::U64))
                if matches!(f.parameters.as_slice(), [Ty::Nominal(_)]) =>
            {
                ResultBinding::Word
            }
            (
                [
                    Flow::Deliver {
                        inputs: sources,
                        outputs,
                    },
                ],
                Ty::Nominal(key),
            ) if sources.iter().copied().eq(0..inputs.len()) => {
                buffers.push(Buffer::Result(key.clone()));
                let groups = op
                    .inputs
                    .values()
                    .all(|r| matches!(r, Resource::Package(_)));
                let preserved_roots = !inputs.is_empty() && inputs.len() == outputs.len();
                for (i, output) in outputs.iter().enumerate() {
                    let root = match &output.resource {
                        Resource::Package(k) if declarations.packages.contains(k) && groups => None,
                        Resource::Tree(k)
                            if declarations.trees.contains(k) && inputs.is_empty() =>
                        {
                            None
                        }
                        Resource::Tree(k)
                            if declarations.trees.contains(k)
                                && preserved_roots
                                && op.inputs.get(&i) == Some(&output.resource) =>
                        {
                            Some(i)
                        }
                        _ => return None,
                    };
                    if root != output.root {
                        return None;
                    }
                }
                match outputs.as_slice() {
                    [
                        Delivery {
                            slot: Slot::Result,
                            resource: r @ Resource::Package(k),
                            ..
                        },
                    ] if k == key => ResultBinding::Single(self.resource(r)?),
                    _ => {
                        let product = self.product(outputs)?;
                        if self.products[product].0 != *key {
                            return None;
                        }
                        ResultBinding::Fields(product)
                    }
                }
            }
            _ => return None,
        };
        (buffers == op.buffers).then_some(BindingPlan { inputs, result })
    }
}

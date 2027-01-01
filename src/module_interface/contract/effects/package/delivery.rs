//! Encode an already checked private product. V4 can expose only a subset
//! of the flows proved from declarations and the stored originals.
use super::*;
use crate::predicate_logic::delivery::word::Cut;

impl SealedExit {
    /// V4 encoding of the arity of a *proved* package flow. This mapping
    /// has no access to an implementation, heap, field or permission.
    pub(crate) fn package(inputs: usize, outputs: usize) -> Option<Self> {
        match (inputs, outputs) {
            (0, 1) => Some(Self::PackageCreated),
            (1, 0) => Some(Self::PackageReleased),
            (1, 1) => Some(Self::PackageReturned),
            (1, 2) => Some(Self::PackageSplit),
            (2, 1) => Some(Self::PackageMerged),
            _ => None,
        }
    }
}

impl Checked {
    pub(in crate::module_interface::contract::effects) fn v4(
        self,
    ) -> Option<(SealedExit, ObservedEffects)> {
        let width = self.outcomes.first()?.len();
        let exit = SealedExit::package(self.inputs.len(), width)?;
        for output in &self.outcomes {
            if output.len() != width {
                return None;
            }
            // V4 promises a one-leaf anchor in both orientations. Recover
            // the cut from actual groups; never manufacture a library equation.
            let cut = match (self.inputs.as_slice(), output.as_slice()) {
                ([whole], [base, extra]) | ([base, extra], [whole]) => {
                    Cut::recover(base, extra, whole)?
                }
                _ => continue,
            };
            if cut.left != 1 {
                return None;
            }
        }
        Some((exit, self.effects))
    }
}

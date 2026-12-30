use super::*;

/// A normalized path fact derived from program structure.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PathFact {
    /// A comparison to the literal null address; the temporary constant need
    /// not survive a CFG edge. This is a pure fact, never access authority.
    NullAddress {
        value: VirValueId,
        expected: bool,
    },
    Boolean {
        value: VirValueId,
        expected: bool,
    },
    Comparison {
        predicate: VirIntegerPredicate,
        left: VirValueId,
        right: VirValueId,
    },
}

impl PathFact {
    #[must_use]
    pub const fn boolean(value: VirValueId, expected: bool) -> Self {
        Self::Boolean { value, expected }
    }

    /// Creates a canonical comparison. Symmetric predicates and reversed
    /// operands normalize to one representation.
    #[must_use]
    pub const fn comparison(
        predicate: VirIntegerPredicate,
        left: VirValueId,
        right: VirValueId,
    ) -> Self {
        if left.get() <= right.get() {
            Self::Comparison {
                predicate,
                left,
                right,
            }
        } else {
            Self::Comparison {
                predicate: swap_comparison_operands(predicate),
                left: right,
                right: left,
            }
        }
    }

    #[must_use]
    pub const fn negated(self) -> Self {
        match self {
            Self::NullAddress { value, expected } => Self::NullAddress {
                value,
                expected: !expected,
            },
            Self::Boolean { value, expected } => Self::Boolean {
                value,
                expected: !expected,
            },
            Self::Comparison {
                predicate,
                left,
                right,
            } => Self::Comparison {
                predicate: negate_comparison(predicate),
                left,
                right,
            },
        }
    }

    const fn constant_truth(self) -> Option<bool> {
        match self {
            Self::Comparison {
                predicate,
                left,
                right,
            } if left.get() == right.get() => Some(matches!(
                predicate,
                VirIntegerPredicate::Equal
                    | VirIntegerPredicate::LessOrEqual
                    | VirIntegerPredicate::GreaterOrEqual
            )),
            Self::NullAddress { .. } | Self::Boolean { .. } | Self::Comparison { .. } => None,
        }
    }
}

pub(in crate::verifier::resource) const fn swap_comparison_operands(
    predicate: VirIntegerPredicate,
) -> VirIntegerPredicate {
    match predicate {
        VirIntegerPredicate::Equal => VirIntegerPredicate::Equal,
        VirIntegerPredicate::NotEqual => VirIntegerPredicate::NotEqual,
        VirIntegerPredicate::LessThan => VirIntegerPredicate::GreaterThan,
        VirIntegerPredicate::LessOrEqual => VirIntegerPredicate::GreaterOrEqual,
        VirIntegerPredicate::GreaterThan => VirIntegerPredicate::LessThan,
        VirIntegerPredicate::GreaterOrEqual => VirIntegerPredicate::LessOrEqual,
    }
}

const fn negate_comparison(predicate: VirIntegerPredicate) -> VirIntegerPredicate {
    match predicate {
        VirIntegerPredicate::Equal => VirIntegerPredicate::NotEqual,
        VirIntegerPredicate::NotEqual => VirIntegerPredicate::Equal,
        VirIntegerPredicate::LessThan => VirIntegerPredicate::GreaterOrEqual,
        VirIntegerPredicate::LessOrEqual => VirIntegerPredicate::GreaterThan,
        VirIntegerPredicate::GreaterThan => VirIntegerPredicate::LessOrEqual,
        VirIntegerPredicate::GreaterOrEqual => VirIntegerPredicate::LessThan,
    }
}

/// Conjunctive facts that hold on every execution represented by a state.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PathCondition {
    Unreachable,
    Reachable(BTreeSet<PathFact>),
}

impl PathCondition {
    #[must_use]
    pub const fn empty() -> Self {
        Self::Reachable(BTreeSet::new())
    }

    #[must_use]
    pub const fn unreachable() -> Self {
        Self::Unreachable
    }

    #[must_use]
    pub const fn is_reachable(&self) -> bool {
        matches!(self, Self::Reachable(_))
    }

    #[must_use]
    pub const fn facts(&self) -> Option<&BTreeSet<PathFact>> {
        match self {
            Self::Unreachable => None,
            Self::Reachable(facts) => Some(facts),
        }
    }

    #[must_use]
    pub fn atom_count(&self) -> usize {
        self.facts().map_or(0, BTreeSet::len)
    }

    #[must_use]
    pub fn implies(&self, fact: PathFact) -> bool {
        match self {
            Self::Unreachable => true,
            Self::Reachable(facts) => facts.contains(&fact),
        }
    }

    /// Adds one structurally derived fact. A direct fact/negation conflict
    /// makes the path unreachable; deeper solver reasoning belongs to 5.2+.
    pub fn conjoin(&mut self, fact: PathFact) {
        let Self::Reachable(facts) = self else {
            return;
        };
        if let Some(truth) = fact.constant_truth() {
            if !truth {
                *self = Self::Unreachable;
            }
            return;
        }
        if facts.contains(&fact.negated()) {
            *self = Self::Unreachable;
        } else {
            facts.insert(fact);
        }
    }

    fn forget_value(&mut self, id: VirValueId) {
        if let Self::Reachable(facts) = self {
            facts.retain(|fact| match fact {
                PathFact::NullAddress { value, .. } | PathFact::Boolean { value, .. } => {
                    *value != id
                }
                PathFact::Comparison { left, right, .. } => *left != id && *right != id,
            });
        }
    }

    /// Facts guaranteed on either incoming path. Unreachable is the join
    /// identity because it contributes no concrete executions.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Unreachable, right) => right.clone(),
            (left, Self::Unreachable) => left.clone(),
            (Self::Reachable(left), Self::Reachable(right)) => {
                Self::Reachable(left.intersection(right).copied().collect())
            }
        }
    }

    fn project(&self, renames: &[(VirValueId, VirValueId)]) -> Self {
        let Self::Reachable(facts) = self else {
            return Self::Unreachable;
        };
        // Repeated scalar arguments are legal. Keeping one deterministic
        // target per source retains a sound subset without a Cartesian blowup.
        let mut first_target_by_source = BTreeMap::new();
        for &(source, target) in renames {
            first_target_by_source
                .entry(source)
                .and_modify(|first: &mut VirValueId| *first = (*first).min(target))
                .or_insert(target);
        }

        let mut projected = Self::empty();
        for fact in facts {
            let renamed = match *fact {
                PathFact::NullAddress { value, expected } => first_target_by_source
                    .get(&value)
                    .copied()
                    .map(|value| PathFact::NullAddress { value, expected }),
                PathFact::Boolean { value, expected } => first_target_by_source
                    .get(&value)
                    .copied()
                    .map(|value| PathFact::boolean(value, expected)),
                PathFact::Comparison {
                    predicate,
                    left,
                    right,
                } => first_target_by_source
                    .get(&left)
                    .copied()
                    .zip(first_target_by_source.get(&right).copied())
                    .map(|(left, right)| PathFact::comparison(predicate, left, right)),
            };
            if let Some(fact) = renamed {
                projected.conjoin(fact);
            }
        }
        projected
    }
}

impl Default for PathCondition {
    fn default() -> Self {
        Self::empty()
    }
}

/// Complete abstract resource facts at one VIR program point.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ResourceState {
    pub(super) next_predicate_scope: u64,
    pub(super) predicates: PredicateLedger,
    pub(super) relations: RelationState,
    pub(super) path_condition: PathCondition,
    pub(super) allocations: BTreeMap<AbstractAllocationId, AbstractAllocation>,
    pub(super) values: BTreeMap<VirValueId, AbstractValue>,
    pub(super) word_expressions: BTreeMap<VirValueId, AffineExpression>,
    pub(super) bool_origins: BTreeMap<VirValueId, BoolOrigin>,
    pub(super) word_origins: BTreeMap<VirValueId, ScalarOrigin>,
    pub(super) loans: BTreeMap<VirLoanId, AbstractLoan>,
    pub(super) loan_precision_losses: BTreeSet<LoanPrecisionLoss>,
}

impl ResourceState {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            next_predicate_scope: 0,
            predicates: PredicateLedger::new(),
            relations: RelationState::new(),
            path_condition: PathCondition::empty(),
            allocations: BTreeMap::new(),
            values: BTreeMap::new(),
            word_expressions: BTreeMap::new(),
            bool_origins: BTreeMap::new(),
            word_origins: BTreeMap::new(),
            loans: BTreeMap::new(),
            loan_precision_losses: BTreeSet::new(),
        }
    }

    #[must_use]
    pub const fn unreachable() -> Self {
        Self {
            next_predicate_scope: 0,
            predicates: PredicateLedger::new(),
            relations: RelationState::new(),
            path_condition: PathCondition::unreachable(),
            allocations: BTreeMap::new(),
            values: BTreeMap::new(),
            word_expressions: BTreeMap::new(),
            bool_origins: BTreeMap::new(),
            word_origins: BTreeMap::new(),
            loans: BTreeMap::new(),
            loan_precision_losses: BTreeSet::new(),
        }
    }

    #[must_use]
    pub const fn path_condition(&self) -> &PathCondition {
        &self.path_condition
    }

    pub fn conjoin_path_fact(&mut self, fact: PathFact) {
        if let Some(null) = self.null_comparison_fact(fact) {
            self.path_condition.conjoin(null);
        }
        self.path_condition.conjoin(fact);
    }

    pub(in crate::verifier) fn forget_path_condition(&mut self) {
        if self.path_condition.is_reachable() {
            self.path_condition = PathCondition::empty();
        }
    }

    pub(in crate::verifier) fn same_resource_facts(&self, other: &Self) -> bool {
        self.join_predicates(other).is_ok()
            && self.allocations == other.allocations
            && resource_values(&self.values) == resource_values(&other.values)
            && self.loans == other.loans
            && self.loan_precision_losses == other.loan_precision_losses
    }

    // No open or hidden predicate, pending extraction, or loan (including
    // imprecise loans) may remain behind a scalar-only resource boundary.
    pub(crate) fn local_responsibilities_empty(&self) -> bool {
        self.predicates == PredicateLedger::new()
            && self.loans.is_empty()
            && self.loan_precision_losses.is_empty()
    }

    #[must_use]
    pub const fn allocations(&self) -> &BTreeMap<AbstractAllocationId, AbstractAllocation> {
        &self.allocations
    }

    #[must_use]
    pub fn allocation(&self, id: AbstractAllocationId) -> Option<&AbstractAllocation> {
        self.allocations.get(&id)
    }

    pub fn allocation_mut(&mut self, id: AbstractAllocationId) -> Option<&mut AbstractAllocation> {
        self.allocations.get_mut(&id)
    }

    pub fn define_allocation(
        &mut self,
        id: AbstractAllocationId,
        allocation: AbstractAllocation,
    ) -> Result<(), ResourceStateDefinitionError> {
        // A missing allocation record is not proof that a package's resource
        // retired. Preserve the old instance until its responsibility closes.
        if !self.allocations.contains_key(&id) && self.predicate_references_allocation(id) {
            return Err(ResourceStateDefinitionError::AllocationInstanceStillReferenced(id));
        }
        if !self.allocations.contains_key(&id)
            && self.allocations.len() >= instance::MAX_ALLOCATION_SLOTS
        {
            return Err(ResourceStateDefinitionError::AllocationInstanceBudget);
        }
        let result = match self.allocations.entry(id) {
            Entry::Vacant(entry) => {
                entry.insert(allocation);
                Ok(())
            }
            Entry::Occupied(_) => Err(ResourceStateDefinitionError::DuplicateAllocation(id)),
        };
        if result.is_ok() {
            self.forget_inductive_predicate_addresses(id);
        }
        result
    }

    pub(in crate::verifier) fn replace_allocation(
        &mut self,
        id: AbstractAllocationId,
        allocation: AbstractAllocation,
    ) {
        self.allocations.insert(id, allocation);
    }

    #[must_use]
    pub const fn values(&self) -> &BTreeMap<VirValueId, AbstractValue> {
        &self.values
    }

    #[must_use]
    pub fn value(&self, id: VirValueId) -> Option<&AbstractValue> {
        self.values.get(&id)
    }

    pub fn value_mut(&mut self, id: VirValueId) -> Option<&mut AbstractValue> {
        // Arbitrary abstract-value replacement cannot retain old numeric
        // relations. Branch narrowing uses the monotone helper below instead.
        self.relations.forget_value(id);
        self.path_condition.forget_value(id);
        self.bool_origins.remove(&id);
        self.word_origins.remove(&id);
        // Other live words retain their values, but an expression naming the
        // replaced SSA root would now equate them to a different value.
        self.word_expressions.retain(|value, expression| {
            *value != id
                && expression
                    .terms()
                    .into_iter()
                    .flatten()
                    .all(|(root, _)| root != id)
        });
        self.forget_predicate_local_alias(id);
        for allocation in self.allocations.values_mut() {
            allocation.initialization_prefixes.forget_value(id);
        }
        self.values.get_mut(&id)
    }

    /// Monotone Boolean restriction preserves immutable origins and aliases.
    /// Arbitrary replacements must continue to use value_mut instead.
    pub(in crate::verifier) fn narrow_bool_value(
        &mut self,
        id: VirValueId,
        expected: bool,
    ) -> bool {
        let Some(AbstractValue::Bool(value)) = self.values.get_mut(&id) else {
            return false;
        };
        if matches!(
            (*value, expected),
            (AbstractBool::True, false) | (AbstractBool::False, true)
        ) {
            return false;
        }
        *value = if expected {
            AbstractBool::True
        } else {
            AbstractBool::False
        };
        true
    }

    /// Refine an existing address from checked coordinate facts. This does
    /// not replace its identity, domain, footprint, or resource authority.
    pub(in crate::verifier) fn narrow_pointer_offset(
        &mut self,
        id: VirValueId,
        interval: U64Interval,
    ) -> bool {
        let Some(AbstractValue::Pointer(pointer)) = self.values.get_mut(&id) else {
            return false;
        };
        let Some(interval) = pointer.offset_bytes.intersection(interval) else {
            return false;
        };
        pointer.offset_bytes = interval;
        true
    }

    pub fn relations(&self) -> &RelationState {
        &self.relations
    }

    pub(in crate::verifier) fn learn_relations(
        &mut self,
        premises: &[DifferencePremise],
        limits: DifferenceLimits,
    ) {
        self.relations.learn(premises, &self.values, limits);
        self.reduce_relation_intervals();
    }

    pub(in crate::verifier) fn limit_relations(&mut self, limits: DifferenceLimits) {
        self.relations.limit(limits);
    }

    pub(in crate::verifier) fn reduce_relation_intervals(&mut self) {
        // These bounds are already established in this whole resource case;
        // narrowing never imports a goal or a guessed loop invariant.
        for bound in self.relations.bounds().collect::<Vec<_>>() {
            let refinement = match (bound.left, bound.right) {
                (Some(value), None) => u64::try_from(bound.bound)
                    .ok()
                    .map(|upper| (value, 0, upper)),
                (None, Some(value)) => bound
                    .bound
                    .checked_neg()
                    .and_then(|n| u64::try_from(n).ok())
                    .map(|lower| (value, lower, u64::MAX)),
                _ => None,
            };
            if let Some((value, lower, upper)) = refinement {
                self.narrow_word_interval(
                    value,
                    U64Interval::new(lower, upper).expect("ordered unsigned relation bound"),
                );
            }
        }
    }

    /// Restrict just the immutable SSA argument for one case of an exhaustive
    /// split. Do not feed this trial value back into the storage or aliases
    /// against which the case's actual comparison must be checked.
    pub(in crate::verifier) fn restrict_word_case(
        &mut self,
        id: VirValueId,
        cell: U64Interval,
    ) -> Option<()> {
        let AbstractValue::U64(current) = self.values.get_mut(&id)? else {
            return None;
        };
        if current.intersection(cell) != Some(cell) {
            return None;
        }
        *current = cell;
        Some(())
    }

    pub(in crate::verifier) fn narrow_word_interval(
        &mut self,
        id: VirValueId,
        interval: U64Interval,
    ) {
        if let Some(AbstractValue::U64(current)) = self.values.get_mut(&id)
            && let Some(narrowed) = current.intersection(interval)
        {
            *current = narrowed;
            self.narrow_word_history(id, narrowed);
        }
    }

    pub fn define_value(
        &mut self,
        id: VirValueId,
        value: AbstractValue,
    ) -> Result<(), ResourceStateDefinitionError> {
        match self.values.entry(id) {
            Entry::Vacant(entry) => {
                entry.insert(value);
                Ok(())
            }
            Entry::Occupied(_) => Err(ResourceStateDefinitionError::DuplicateValue(id)),
        }
    }

    #[must_use]
    pub fn word_expression(&self, id: VirValueId) -> Option<AffineExpression> {
        self.word_expressions.get(&id).copied()
    }

    pub(in crate::verifier) fn set_word_expression(
        &mut self,
        id: VirValueId,
        expression: AffineExpression,
    ) {
        self.word_expressions.insert(id, expression);
    }

    pub(in crate::verifier) fn clear_word_expression(&mut self, id: VirValueId) {
        self.word_expressions.remove(&id);
    }

    #[must_use]
    pub const fn loans(&self) -> &BTreeMap<VirLoanId, AbstractLoan> {
        &self.loans
    }

    #[must_use]
    pub fn loan(&self, id: VirLoanId) -> Option<&AbstractLoan> {
        self.loans.get(&id)
    }

    pub fn loan_mut(&mut self, id: VirLoanId) -> Option<&mut AbstractLoan> {
        self.loans.get_mut(&id)
    }

    pub fn define_loan(
        &mut self,
        id: VirLoanId,
        loan: AbstractLoan,
    ) -> Result<(), ResourceStateDefinitionError> {
        match self.loans.entry(id) {
            Entry::Vacant(entry) => {
                entry.insert(loan);
                Ok(())
            }
            Entry::Occupied(_) => Err(ResourceStateDefinitionError::DuplicateLoan(id)),
        }
    }

    /// Installs the next dynamic instance of one statically unique loan site.
    /// A loop may execute that site again only after the previous instance is
    /// definitely ended; live or uncertain instances remain a closed error.
    pub(in crate::verifier) fn define_next_loan_instance(
        &mut self,
        id: VirLoanId,
        loan: AbstractLoan,
    ) -> Result<(), ResourceStateDefinitionError> {
        // A surviving predicate still names the previous dynamic instance.
        // Reusing its static site would silently retarget that obligation.
        if self.predicate_references_loan(id) {
            return Err(ResourceStateDefinitionError::DuplicateLoan(id));
        }
        match self.loans.entry(id) {
            Entry::Vacant(entry) => {
                entry.insert(loan);
                Ok(())
            }
            Entry::Occupied(mut entry) if matches!(entry.get().activity(), LoanActivity::Ended) => {
                entry.insert(loan);
                Ok(())
            }
            Entry::Occupied(_) => Err(ResourceStateDefinitionError::DuplicateLoan(id)),
        }
    }

    pub fn mark_loan_precision_loss(&mut self, loss: LoanPrecisionLoss) {
        self.loan_precision_losses.insert(loss);
    }

    #[must_use]
    pub const fn loan_precision_losses(&self) -> &BTreeSet<LoanPrecisionLoss> {
        &self.loan_precision_losses
    }

    /// Keeps allocation facts while projecting path facts onto CFG edge
    /// arguments. Target values are deliberately left empty for the CFG
    /// transfer to define after checking types and linear permission moves.
    #[must_use]
    pub(in crate::verifier) fn project_cfg_edge(
        &self,
        renames: &[(VirValueId, VirValueId)],
    ) -> Self {
        if !self.path_condition.is_reachable() {
            return Self::unreachable();
        }
        let remapper = ExpressionRemapper::new(self, renames);
        let mut word_expressions = BTreeMap::new();
        for &(source, target) in renames {
            if let Some(expression) = self.word_expression(source)
                && let Some(expression) = remapper.expression(expression)
            {
                word_expressions.entry(target).or_insert(expression);
            }
        }
        Self {
            next_predicate_scope: self.next_predicate_scope,
            predicates: self.project_predicates(&remapper, renames),
            path_condition: self
                .path_condition
                .project(&self.address_path_renames(renames)),
            relations: self.relations.project_affine(
                &renames
                    .iter()
                    .copied()
                    .filter(|(source, _)| {
                        matches!(self.value(*source), Some(AbstractValue::U64(_)))
                    })
                    .collect::<Vec<_>>(),
                self.word_expressions
                    .iter()
                    .map(|(id, expression)| (*id, *expression)),
            ),
            allocations: self
                .allocations
                .iter()
                .map(|(id, allocation)| (*id, allocation.project_cfg_edge(&remapper, &self.values)))
                .collect(),
            values: BTreeMap::new(),
            bool_origins: {
                // Ambiguous target mappings must not choose one source's identity.
                let mut origins = BTreeMap::new();
                for &(source, target) in renames {
                    let origin = self.bool_origin(source);
                    origins
                        .entry(target)
                        .and_modify(|old| {
                            if *old != origin {
                                *old = None;
                            }
                        })
                        .or_insert(origin);
                }
                origins
                    .into_iter()
                    .filter_map(|(id, o)| o.map(|o| (id, o)))
                    .take(256)
                    .collect()
            },
            word_origins: {
                let mut origins = BTreeMap::new();
                for &(source, target) in renames {
                    let origin = self.word_origin(source);
                    origins
                        .entry(target)
                        .and_modify(|old| {
                            if *old != origin {
                                *old = None;
                            }
                        })
                        .or_insert(origin);
                }
                origins
                    .into_iter()
                    .filter_map(|(id, o)| o.map(|o| (id, o)))
                    .take(256)
                    .collect()
            },
            word_expressions,
            loans: self
                .loans
                .iter()
                .map(|(id, loan)| (*id, loan.project_cfg_edge(&remapper)))
                .collect(),
            loan_precision_losses: self.loan_precision_losses.clone(),
        }
    }

    /// Sufficient whole-state inclusion by join absorption. Numeric loss tags
    /// are diagnostic; all resource facts (including loan losses) remain checked.
    pub(in crate::verifier) fn covers_cfg_case(&self, incoming: &Self) -> bool {
        let Ok(mut joined) = self.join(incoming) else {
            return false;
        };
        if !joined.relations.bounds().eq(self.relations.bounds())
            || joined.relations.disequalities() != self.relations.disequalities()
        {
            return false;
        }
        joined.relations = self.relations.clone();
        joined == *self
    }

    /// Least upper bound for control-flow convergence.
    ///
    /// Value facts missing from either reachable predecessor are dropped, but
    /// outstanding allocation ownership is retained conservatively. CFG edge
    /// transfer must rename arguments to target block parameters before this
    /// operation, so retaining only common value IDs is intentional.
    pub fn join(&self, other: &Self) -> Result<Self, ResourceJoinError> {
        if !self.path_condition.is_reachable() {
            return Ok(other.clone());
        }
        if !other.path_condition.is_reachable() {
            return Ok(self.clone());
        }

        let predicates = self.join_predicates(other)?;
        let allocations = instance::join_allocations(&self.allocations, &other.allocations)?;

        let mut values = BTreeMap::new();
        for (id, left) in &self.values {
            if let Some(right) = other.values.get(id) {
                values.insert(*id, (*left).join(*right, *id)?);
            }
        }

        let mut word_expressions = BTreeMap::new();
        for (id, left) in &self.word_expressions {
            if other.word_expressions.get(id) == Some(left) {
                word_expressions.insert(*id, *left);
            }
        }

        let (loans, loan_join_lost) = join_loans(&self.loans, &other.loans)?;
        let mut loan_precision_losses = self.loan_precision_losses.clone();
        loan_precision_losses.extend(other.loan_precision_losses.iter().copied());
        if loan_join_lost {
            loan_precision_losses.insert(LoanPrecisionLoss::LoanJoin);
        }

        let result = Self {
            next_predicate_scope: self.next_predicate_scope.max(other.next_predicate_scope),
            predicates: PredicateLedger {
                extraction: self.predicates.extraction.clone(),
                finite: predicates.instances,
                compositions: self.predicates.compositions.clone(),
                inductive: self.predicates.inductive.clone(),
                sealed_inductive: self.predicates.sealed_inductive.clone(),
            },
            bool_origins: self
                .bool_origins
                .iter()
                .filter(|(id, o)| other.bool_origins.get(id) == Some(o))
                .map(|(id, o)| (*id, *o))
                .collect(),
            word_origins: self
                .word_origins
                .iter()
                .filter(|(id, o)| other.word_origins.get(id) == Some(o))
                .map(|(id, o)| (*id, *o))
                .collect(),
            path_condition: self.path_condition.join(&other.path_condition),
            relations: self.relations.join(&other.relations),
            allocations,
            values,
            word_expressions,
            loans,
            loan_precision_losses,
        };
        result.check_joined_predicates(&predicates.recheck)?;
        result.check_joined_inductive()?;
        Ok(result)
    }

    /// Widening for cyclic CFG entries.
    ///
    /// Structural/resource components use their conservative join while
    /// numeric and pointer-offset intervals accelerate expanding bounds to the
    /// domain limits. Callers must first establish that `next` is an ascending
    /// join successor of `self`.
    pub fn widen(&self, next: &Self) -> Result<Self, ResourceJoinError> {
        if !self.path_condition.is_reachable() {
            return Ok(next.clone());
        }
        if !next.path_condition.is_reachable() {
            return Ok(self.clone());
        }

        let predicates = self.widen_predicates(next)?;
        let mut allocations = instance::join_allocations(&self.allocations, &next.allocations)?;
        for (id, allocation) in &mut allocations {
            if let (Some(left), Some(right)) = (self.allocation(*id), next.allocation(*id)) {
                allocation.widen_scalar_contents(left, right);
            }
        }

        let mut values = BTreeMap::new();
        for (id, current) in &self.values {
            if let Some(next) = next.values.get(id) {
                values.insert(*id, (*current).widen(*next, *id)?);
            }
        }

        let mut word_expressions = BTreeMap::new();
        for (id, current) in &self.word_expressions {
            if next.word_expressions.get(id) == Some(current) {
                word_expressions.insert(*id, *current);
            }
        }

        let (loans, loan_widening_lost) = join_loans(&self.loans, &next.loans)?;
        let mut loan_precision_losses = self.loan_precision_losses.clone();
        loan_precision_losses.extend(next.loan_precision_losses.iter().copied());
        if loan_widening_lost {
            loan_precision_losses.insert(LoanPrecisionLoss::LoanLoopWidening);
        }

        let result = Self {
            next_predicate_scope: self.next_predicate_scope.max(next.next_predicate_scope),
            predicates: PredicateLedger {
                extraction: self.predicates.extraction.clone(),
                finite: predicates.instances,
                compositions: self.predicates.compositions.clone(),
                inductive: self.predicates.inductive.clone(),
                sealed_inductive: self.predicates.sealed_inductive.clone(),
            },
            bool_origins: self
                .bool_origins
                .iter()
                .filter(|(id, o)| next.bool_origins.get(id) == Some(o))
                .map(|(id, o)| (*id, *o))
                .collect(),
            word_origins: self
                .word_origins
                .iter()
                .filter(|(id, o)| next.word_origins.get(id) == Some(o))
                .map(|(id, o)| (*id, *o))
                .collect(),
            path_condition: self.path_condition.join(&next.path_condition),
            relations: self.relations.widen(&next.relations),
            allocations,
            values,
            word_expressions,
            loans,
            loan_precision_losses,
        };
        result.check_joined_predicates(&predicates.recheck)?;
        result.check_joined_inductive()?;
        Ok(result)
    }
}

pub(super) fn join_loans(
    left: &BTreeMap<VirLoanId, AbstractLoan>,
    right: &BTreeMap<VirLoanId, AbstractLoan>,
) -> Result<(BTreeMap<VirLoanId, AbstractLoan>, bool), ResourceJoinError> {
    let mut joined = BTreeMap::new();
    let mut precision_lost = false;
    for id in left
        .keys()
        .chain(right.keys())
        .copied()
        .collect::<BTreeSet<_>>()
    {
        let loan = match (left.get(&id), right.get(&id)) {
            (Some(left), Some(right)) => {
                let result = left.join(right, id)?;
                // Ended, authority-free instances are tombstones only. Their
                // old offsets can differ across loop iterations without
                // losing any live alias/permission obligation.
                let ended = left.activity == LoanActivity::Ended
                    && right.activity == LoanActivity::Ended
                    && left.authorities.is_empty()
                    && right.authorities.is_empty();
                precision_lost |= !ended && (result != *left || result != *right);
                Some(result)
            }
            // An ended loan carries no live authority.  Dropping its
            // tombstone when the other alternative has never executed that
            // static site is exact, and lets a loop-local LoanBegin represent
            // a fresh dynamic instance on the next iteration.
            (Some(loan), None) | (None, Some(loan))
                if matches!(loan.activity(), LoanActivity::Ended) =>
            {
                None
            }
            (Some(loan), None) | (None, Some(loan)) => {
                let result = loan.join_absent();
                precision_lost |=
                    result != *loan || !matches!(loan.activity(), LoanActivity::Ended);
                Some(result)
            }
            (None, None) => unreachable!(),
        };
        if let Some(loan) = loan {
            joined.insert(id, loan);
        }
    }
    Ok((joined, precision_lost))
}

fn resource_values(
    values: &BTreeMap<VirValueId, AbstractValue>,
) -> BTreeMap<VirValueId, AbstractValue> {
    values
        .iter()
        .filter_map(|(id, value)| {
            matches!(
                value,
                AbstractValue::Pointer(_)
                    | AbstractValue::Permission(_)
                    | AbstractValue::EnumDiscriminant(_)
            )
            .then_some((*id, *value))
        })
        .collect()
}

pub(in crate::verifier) struct ExpressionRemapper {
    pub(super) roots: BTreeMap<VirValueId, VirValueId>,
    pub(super) expressions: Vec<(AffineExpression, VirValueId)>,
    pub(super) prefix_expressions: Vec<(AffineExpression, VirValueId)>,
}

impl ExpressionRemapper {
    pub(in crate::verifier) fn new(
        state: &ResourceState,
        renames: &[(VirValueId, VirValueId)],
    ) -> Self {
        let mut roots = BTreeMap::new();
        let mut expressions = Vec::new();
        let mut prefix_expressions = Vec::new();
        for &(source, target) in renames {
            roots.entry(source).or_insert(target);
            if let Some(AbstractValue::U64(value)) = state.value(source) {
                prefix_expressions.push((AffineExpression::identity(source), target));
                let expression = state.word_expression(source).unwrap_or_else(|| {
                    value
                        .exact_value()
                        .map(AffineExpression::constant)
                        .unwrap_or_else(|| AffineExpression::identity(source))
                });
                prefix_expressions.push((expression, target));
            }
            if let Some(expression) = state.word_expression(source)
                && !expressions.iter().any(|(known, _)| *known == expression)
            {
                expressions.push((expression, target));
            }
        }
        // An identity-view result (or zero-start slice length) can carry a
        // root under a new SSA ID. Only exact x aliases may rename scaled
        // endpoints; arbitrary x+k expressions are not treated as identities.
        for (expression, target) in &expressions {
            if expression.scale() == 1
                && expression.addend() == 0
                && let Some(root) = expression.root()
            {
                roots.entry(root).or_insert(*target);
            }
        }
        Self {
            roots,
            expressions,
            prefix_expressions,
        }
    }

    pub(in crate::verifier) fn expression(
        &self,
        expression: AffineExpression,
    ) -> Option<AffineExpression> {
        if expression.is_constant() {
            return Some(expression);
        }
        // Preserve a fixed-stride decomposition when every root is carried
        // by the edge. Replacing i+width with a fresh endpoint identity loses
        // the chunk width and forces unnecessary DBM equalities/closure.
        if let Some(renamed) = expression.rename_root(&self.roots) {
            return Some(renamed);
        }
        if let Some((_, target)) = self
            .expressions
            .iter()
            .find(|(known, _)| *known == expression)
        {
            return Some(AffineExpression::identity(*target));
        }
        None
    }

    pub(in crate::verifier) fn bound(
        &self,
        bound: SymbolicRangeBound,
    ) -> Option<SymbolicRangeBound> {
        Some(SymbolicRangeBound::new(
            self.expression(bound.expression())?,
            bound.interval(),
        ))
    }

    pub(in crate::verifier) fn range(&self, range: AbstractByteRange) -> AbstractByteRange {
        match range {
            AbstractByteRange::Exact(_) | AbstractByteRange::Unknown => range,
            AbstractByteRange::Symbolic { start, end } => {
                match (self.bound(start), self.bound(end)) {
                    (Some(start), Some(end)) => AbstractByteRange::from_bounds(start, end),
                    _ => AbstractByteRange::Unknown,
                }
            }
        }
    }

    pub(in crate::verifier) fn value(&self, value: AbstractValue) -> AbstractValue {
        match value {
            AbstractValue::Pointer(pointer) => AbstractValue::Pointer(self.pointer(pointer)),
            AbstractValue::Permission(permission) => {
                AbstractValue::Permission(self.permission(permission))
            }
            AbstractValue::EnumDiscriminant(fact) => {
                AbstractValue::EnumDiscriminant(EnumDiscriminantFact::new(
                    fact.interval(),
                    self.pointer(fact.pointer()),
                    fact.access(),
                ))
            }
            AbstractValue::U64(_) | AbstractValue::Bool(_) => value,
        }
    }

    pub(in crate::verifier) fn pointer(&self, pointer: AbstractPointer) -> AbstractPointer {
        pointer
            .with_domain(match pointer.domain() {
                crate::VirPointerDomain::Restricted(range) => {
                    crate::VirPointerDomain::Restricted(self.range(range))
                }
                domain => domain,
            })
            .with_slice_footprint(pointer.slice_footprint().map(|f| f.project(self)))
            .with_offset_expression(
                pointer
                    .offset_expression()
                    .and_then(|expression| self.expression(expression)),
            )
    }

    pub(in crate::verifier) fn permission(
        &self,
        permission: AbstractPermission,
    ) -> AbstractPermission {
        AbstractPermission::new(
            permission.provenance(),
            self.range(permission.range()),
            permission.access(),
            permission.free_capability(),
        )
        .with_availability(permission.availability())
        .with_authority(permission.authority())
    }
}

/// One atomic path-local resource state. Stage 7.1.4 may place bounded guards
/// around cases, but the facts inside a case continue to have this sole owner.
pub type ResourceCase = ResourceState;

/// Invalid definitions or unavailable fresh-instance capacity in one state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceStateDefinitionError {
    AllocationInstanceBudget,
    AllocationInstanceStillReferenced(AbstractAllocationId),
    DuplicateAllocation(AbstractAllocationId),
    DuplicateValue(VirValueId),
    DuplicateLoan(VirLoanId),
}

impl fmt::Display for ResourceStateDefinitionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AllocationInstanceBudget => {
                formatter.write_str("allocation instance slot budget exhausted")
            }
            Self::AllocationInstanceStillReferenced(allocation) => write!(
                formatter,
                "cannot reuse allocation slot {allocation}: a previous instance may still own resources or loan authority"
            ),
            Self::DuplicateAllocation(allocation) => write!(
                formatter,
                "abstract allocation {allocation} is defined more than once"
            ),
            Self::DuplicateValue(value) => {
                write!(
                    formatter,
                    "abstract value %{} is defined more than once",
                    value.get()
                )
            }
            Self::DuplicateLoan(loan) => {
                write!(
                    formatter,
                    "abstract loan l{} is defined more than once",
                    loan.get()
                )
            }
        }
    }
}

impl Error for ResourceStateDefinitionError {}

/// Metadata mismatch or exhausted allocation capacity at a resource-state join.
///
/// These fail analysis rather than returning a partial resource state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceJoinError {
    PredicateStateMismatch,
    AllocationInstanceBudget,
    AllocationRegionMismatch { allocation: AbstractAllocationId },
    AllocationSizeMismatch { allocation: AbstractAllocationId },
    AllocationAlignmentMismatch { allocation: AbstractAllocationId },
    ValueKindMismatch { value: VirValueId },
    LoanMetadataMismatch { loan: VirLoanId },
}

impl fmt::Display for ResourceJoinError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PredicateStateMismatch => formatter
                .write_str("predicate holders or representations differ across reachable paths"),
            Self::AllocationInstanceBudget => formatter
                .write_str("allocation instance slot budget exhausted at resource-state join"),
            Self::AllocationRegionMismatch { allocation } => write!(
                formatter,
                "allocation {allocation} has inconsistent regions at resource-state join"
            ),
            Self::AllocationSizeMismatch { allocation } => write!(
                formatter,
                "allocation {allocation} has inconsistent sizes at resource-state join"
            ),
            Self::AllocationAlignmentMismatch { allocation } => write!(
                formatter,
                "allocation {allocation} has inconsistent alignments at resource-state join"
            ),
            Self::ValueKindMismatch { value } => write!(
                formatter,
                "value %{} has inconsistent kinds at resource-state join",
                value.get()
            ),
            Self::LoanMetadataMismatch { loan } => write!(
                formatter,
                "loan l{} has inconsistent immutable metadata at resource-state join",
                loan.get()
            ),
        }
    }
}

impl Error for ResourceJoinError {}

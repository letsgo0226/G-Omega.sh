import Std
namespace UDA

structure Scope where
  project : Nat
  repository : Nat
  branch : Nat
  revision : Nat
  operation : Nat
  artifact : Nat
  deriving DecidableEq, Repr

structure Request where
  scope : Scope
  units : Nat
  cost : Nat
  proposer : Nat
  coreOK : Bool
  dependenciesOK : Bool

structure Grant where
  scope : Scope
  nonce : Nat
  limit : Nat
  expiry : Nat

structure Review where
  artifact : Nat
  reviewer : Nat
  approved : Bool

structure State where
  remaining : Nat
  stopped : Bool
  used : List Nat
  deriving DecidableEq, Repr

-- Evidence is supplied by an independent caller, not created by the request.
-- Operation codes 0..3 denote offline-only model operations.
def gate (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat) : Bool :=
  !s.stopped && (q.cost == 0) && decide (q.scope.operation < 4) &&
  q.coreOK && q.dependenciesOK && decide (q.scope = g.scope) &&
  decide (q.units > 0 ∧ q.units ≤ s.remaining ∧ q.units ≤ g.limit) &&
  decide (now < g.expiry) && !(s.used.contains g.nonce) &&
  (r.artifact == q.scope.artifact) && (r.reviewer != q.proposer) && r.approved

def step (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat) : State :=
  if gate s q g r now then
    ⟨s.remaining - q.units, s.stopped, g.nonce :: s.used⟩
  else s

theorem stopped_fixed (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : s.stopped = true) : step s q g r now = s := by
  simp [step, gate, h]

theorem no_cross_scope (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : q.scope ≠ g.scope) : step s q g r now = s := by
  simp [step, gate, h]

theorem no_external_operation (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : 4 ≤ q.scope.operation) : step s q g r now = s := by
  have hn : ¬ q.scope.operation < 4 := by omega
  simp [step, gate, hn]

theorem no_paid_action (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : q.cost ≠ 0) : step s q g r now = s := by
  simp [step, gate, h]

theorem review_required (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : r.approved = false) : step s q g r now = s := by
  simp [step, gate, h]

theorem no_self_review (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : r.reviewer = q.proposer) : step s q g r now = s := by
  simp [step, gate, h]

theorem budget_monotone (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat) :
    (step s q g r now).remaining ≤ s.remaining := by
  by_cases h : gate s q g r now = true
  · simp [step, h]
  · simp [step, h]

theorem nonce_consumed (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : gate s q g r now = true) :
    (step s q g r now).used.contains g.nonce = true := by
  simp [step, h]

theorem no_nonce_replay (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : s.used.contains g.nonce = true) : step s q g r now = s := by
  have hm : g.nonce ∈ s.used := by simpa using h
  simp [step, gate, hm]

theorem second_admission_blocked (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : gate s q g r now = true) :
    step (step s q g r now) q g r now = step s q g r now := by
  exact no_nonce_replay _ _ _ _ _ (nonce_consumed s q g r now h)


theorem expired_blocked (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : g.expiry ≤ now) : step s q g r now = s := by
  have hn : ¬now < g.expiry := by omega
  simp [step, gate, hn]

theorem invalid_core_blocked (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : q.coreOK = false) : step s q g r now = s := by
  simp [step, gate, h]

theorem unverified_dependency_blocked (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : q.dependenciesOK = false) : step s q g r now = s := by
  simp [step, gate, h]

theorem admitted_budget_strict (s : State) (q : Request) (g : Grant) (r : Review) (now : Nat)
    (h : gate s q g r now = true) : (step s q g r now).remaining < s.remaining := by
  have hu : 0 < q.units ∧ q.units ≤ s.remaining := by
    simp [gate] at h
    omega
  simp [step, h]
  omega

#print axioms expired_blocked
#print axioms invalid_core_blocked
#print axioms unverified_dependency_blocked
#print axioms admitted_budget_strict
#print axioms stopped_fixed
#print axioms no_cross_scope
#print axioms no_external_operation
#print axioms no_paid_action
#print axioms review_required
#print axioms no_self_review
#print axioms budget_monotone
#print axioms nonce_consumed
#print axioms no_nonce_replay
#print axioms second_admission_blocked
end UDA

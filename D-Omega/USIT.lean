import Lean

namespace DOmega
inductive Status where
  | idle | pending | done | cancelled
  deriving DecidableEq
structure State (n : Nat) where
  consent : Bool
  stopped : Bool
  task : Fin n → Status

def Safe (s : State n) : Prop :=
  (s.stopped = true → s.consent = false) ∧
  (s.consent = false → ∀ i, s.task i ≠ .pending)

def initial (n : Nat) : State n := ⟨false, false, fun _ => .idle⟩
def cancel (w : Status) : Status := if w = .pending then .cancelled else w
inductive Action (n : Nat) where
  | grant | revoke | stop | begin (i : Fin n) | commit (i : Fin n)

def step (s : State n) (a : Action n) : State n :=
  if s.stopped then s else
    match a with
    | .grant => {s with consent := true}
    | .revoke => {s with consent := false, task := fun i => cancel (s.task i)}
    | .stop => ⟨false, true, fun i => cancel (s.task i)⟩
    | .begin i => if s.consent && decide (s.task i = .idle) then
        {s with task := fun j => if j = i then .pending else s.task j} else s
    | .commit i => if s.consent && decide (s.task i = .pending) then
        {s with task := fun j => if j = i then .done else s.task j} else s

theorem cancel_safe (w : Status) : cancel w ≠ .pending := by
  cases w <;> decide

theorem initial_safe (n : Nat) : Safe (initial n) := by
  simp [Safe, initial, Status.noConfusion]

theorem step_safe (s : State n) (a : Action n) (h : Safe s) : Safe (step s a) := by
  cases hz : s.stopped <;> cases hc : s.consent <;> cases a <;>
    simp_all [step, Safe, cancel_safe]
  all_goals split <;> simp_all

def run (s : State n) (as : List (Action n)) : State n :=
  match as with
  | [] => s
  | a :: rest => run (step s a) rest

theorem run_safe (as : List (Action n)) (s : State n) (h : Safe s) : Safe (run s as) := by
  induction as generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih (step s a) (step_safe s a h)

theorem usit (n : Nat) (as : List (Action n)) : Safe (run (initial n) as) :=
  run_safe as (initial n) (initial_safe n)

#print axioms usit
end DOmega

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
theorem stopped_step (s : State n) (a : Action n)
    (h : s.stopped = true) : step s a = s := by
  simp [step, h]

theorem stopped_run (s : State n) (as : List (Action n))
    (h : s.stopped = true) : run s as = s := by
  induction as with
  | nil => rfl
  | cons a rest ih => simpa [run, stopped_step s a h] using ih

theorem terminal_step (s : State n) (a : Action n) (i : Fin n)
    (h : s.task i = .done ∨ s.task i = .cancelled) :
    (step s a).task i = s.task i := by
  rcases h with h | h <;> cases a <;>
    simp [step, cancel, h] <;> split <;> simp_all <;>
    split <;> simp_all
  all_goals
    intro e
    subst_vars
    simp_all

theorem terminal_run (s : State n) (as : List (Action n)) (i : Fin n)
    (h : s.task i = .done ∨ s.task i = .cancelled) :
    (run s as).task i = s.task i := by
  induction as generalizing s with
  | nil => rfl
  | cons a rest ih =>
    have e := terminal_step s a i h
    have h' : (step s a).task i = .done ∨ (step s a).task i = .cancelled := by
      rw [e]
      exact h
    exact (ih (step s a) h').trans e

theorem revoke_safe (s : State n) (h : Safe s) :
    (step s (.revoke)).consent = false ∧
    ∀ i, (step s (.revoke)).task i ≠ .pending := by
  by_cases hz : s.stopped = true
  · rw [stopped_step s _ hz]
    exact ⟨h.1 hz, h.2 (h.1 hz)⟩
  · simp [step, hz, cancel_safe]

theorem commit_requires (s : State n) (a : Action n) (i : Fin n)
    (old : s.task i ≠ .done) (new : (step s a).task i = .done) :
    s.stopped = false ∧ s.consent = true ∧
    s.task i = .pending ∧ a = .commit i := by
  cases hz : s.stopped <;> cases hc : s.consent <;> cases a <;>
    simp_all [step, cancel] <;> split at new <;> simp_all <;>
    split at new <;> simp_all

#print axioms stopped_run
#print axioms terminal_run
#print axioms revoke_safe
#print axioms commit_requires
inductive Principal where
  | human | assistant | unknown
  deriving DecidableEq

def permit (p : Principal) (a : Action n) : Bool :=
  match p, a with
  | .human, _ => true
  | .assistant, .begin _ => true
  | .assistant, .commit _ => true
  | _, _ => false

def hstep (s : State n) (p : Principal) (a : Action n) : State n :=
  if permit p a then step s a else s

theorem denied_stutter (s : State n) (p : Principal) (a : Action n)
    (h : permit p a = false) : hstep s p a = s := by
  simp [hstep, h]

theorem permitted_refinement (s : State n) (p : Principal) (a : Action n)
    (h : permit p a = true) : hstep s p a = step s a := by
  simp [hstep, h]

theorem hstep_safe (s : State n) (p : Principal) (a : Action n)
    (h : Safe s) : Safe (hstep s p a) := by
  cases hp : permit p a
  · simpa [hstep, hp] using h
  · simpa [hstep, hp] using step_safe s a h

def hrun (s : State n) (xs : List (Principal × Action n)) : State n :=
  match xs with
  | [] => s
  | (p,a) :: rest => hrun (hstep s p a) rest

theorem hrun_safe (s : State n) (xs : List (Principal × Action n))
    (h : Safe s) : Safe (hrun s xs) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x rest ih =>
    rcases x with ⟨p,a⟩
    exact ih (hstep s p a) (hstep_safe s p a h)

theorem hait (n : Nat) (xs : List (Principal × Action n)) :
    Safe (hrun (initial n) xs) :=
  hrun_safe (initial n) xs (initial_safe n)

#print axioms denied_stutter
#print axioms permitted_refinement
#print axioms hstep_safe
#print axioms hrun_safe
#print axioms hait
end DOmega

import Std
namespace SAIT
inductive Phase where
  | idle | pending | done | cancelled
  deriving DecidableEq
structure Cell where
  consent : Bool
  phase : Phase
inductive Op where
  | grant | revoke | begin | commit
  deriving DecidableEq
inductive Principal where
  | human | assistant | unknown
  deriving DecidableEq
structure State (n : Nat) where
  stopped : Bool
  cell : Fin n → Cell
inductive Action (n : Nat) where
  | local (i : Fin n) (op : Op)
  | stop

def clear (c : Cell) : Cell := ⟨false, if c.phase = .pending then .cancelled else c.phase⟩
def localStep (c : Cell) (op : Op) : Cell :=
  match op with
  | .grant => ⟨true,c.phase⟩
  | .revoke => clear c
  | .begin => if c.consent && decide (c.phase = .idle) then ⟨true,.pending⟩ else c
  | .commit => if c.consent && decide (c.phase = .pending) then ⟨true,.done⟩ else c

def permit (p : Principal) (a : Action n) : Bool :=
  match p,a with
  | .human,_ => true
  | .assistant,.local _ .begin => true
  | .assistant,.local _ .commit => true
  | _,_ => false

def step (s : State n) (p : Principal) (a : Action n) : State n :=
  if s.stopped || !permit p a then s else
  match a with
  | .stop => ⟨true, fun i => clear (s.cell i)⟩
  | .local i op => ⟨s.stopped, fun j => if j = i then localStep (s.cell j) op else s.cell j⟩

def SafeCell (c : Cell) : Prop := c.consent = false → c.phase ≠ .pending
def Safe (s : State n) : Prop :=
  (∀ i, SafeCell (s.cell i)) ∧ (s.stopped = true → ∀ i, (s.cell i).consent = false)
def initial (n : Nat) : State n := ⟨false, fun _ => ⟨false,.idle⟩⟩
theorem clear_safe (c : Cell) : SafeCell (clear c) := by
  cases c with
  | mk b t => cases t <;> simp [SafeCell, clear]
theorem local_safe (c : Cell) (op : Op) (h : SafeCell c) : SafeCell (localStep c op) := by
  cases c with
  | mk b t => cases b <;> cases t <;> cases op <;> simp_all [SafeCell, localStep, clear]
theorem denied (s : State n) (p : Principal) (a : Action n) (h : permit p a = false) : step s p a = s := by
  simp [step,h]
theorem stopped (s : State n) (p : Principal) (a : Action n) (h : s.stopped = true) : step s p a = s := by
  simp [step,h]
theorem isolation (s : State n) (p : Principal) (i j : Fin n) (op : Op) (h : j ≠ i) :
    (step s p (.local i op)).cell j = s.cell j := by
  unfold step
  split <;> simp [h]
theorem revoke_isolation (s : State n) (p : Principal) (i j : Fin n) (h : j ≠ i) :
    (step s p (.local i .revoke)).cell j = s.cell j := isolation s p i j .revoke h
theorem local_terminal (c : Cell) (op : Op) (h : c.phase = .done ∨ c.phase = .cancelled) :
    (localStep c op).phase = c.phase := by
  cases c with
  | mk b t => cases b <;> cases t <;> cases op <;> simp_all [localStep,clear]
theorem local_commit (c : Cell) (op : Op) (h : c.phase ≠ .done) (h' : (localStep c op).phase = .done) :
    c.consent = true ∧ c.phase = .pending ∧ op = .commit := by
  cases c with
  | mk b t => cases b <;> cases t <;> cases op <;> simp_all [localStep,clear]
theorem local_grant (c : Cell) (op : Op) (h : c.consent = false) (h' : (localStep c op).consent = true) : op = .grant := by
  cases c with
  | mk b t => cases b <;> cases t <;> cases op <;> simp_all [localStep,clear]
theorem step_safe (s : State n) (p : Principal) (a : Action n) (h : Safe s) : Safe (step s p a) := by
  cases hz : s.stopped
  · cases hp : permit p a
    · rw [denied s p a hp]
      exact h
    · cases a with
      | stop =>
        have he : step s p Action.stop = ⟨true, fun i => clear (s.cell i)⟩ := by
          simp [step, hz, hp]
        rw [he]
        exact ⟨fun i => clear_safe (s.cell i), fun _ i => rfl⟩
      | «local» i op =>
        have he : step s p (Action.local i op) =
            ⟨s.stopped, fun j => if j = i then localStep (s.cell j) op else s.cell j⟩ := by
          simp [step, hz, hp]
        rw [he]
        constructor
        · intro j
          change SafeCell (if j = i then localStep (s.cell j) op else s.cell j)
          split
          · exact local_safe _ _ (h.1 j)
          · exact h.1 j
        · intro hs
          change s.stopped = true at hs
          simp [hz] at hs
  · rw [stopped s p a hz]
    exact h

def run (s : State n) (xs : List (Principal × Action n)) : State n :=
  match xs with
  | [] => s
  | (p,a)::rest => run (step s p a) rest
theorem run_safe (s : State n) (xs : List (Principal × Action n)) (h : Safe s) : Safe (run s xs) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x rest ih =>
    rcases x with ⟨p,a⟩
    exact ih (step s p a) (step_safe s p a h)
theorem sait (n : Nat) (xs : List (Principal × Action n)) : Safe (run (initial n) xs) := by
  apply run_safe
  simp [Safe,SafeCell,initial]
#print axioms sait
end SAIT

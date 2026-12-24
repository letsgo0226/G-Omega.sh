import Std
namespace GLanguage
inductive Op where
  | add | sub | mul | div | rem | eq | ne | lt | le | gt | ge
  deriving DecidableEq
def eval (m : Nat) (op : Op) (a b : Nat) : Option Nat :=
  match op with
  | .add => some ((a+b)%m)
  | .sub => some ((a+m-b)%m)
  | .mul => some ((a*b)%m)
  | .div => if b=0 then none else some (a/b)
  | .rem => if b=0 then none else some (a%b)
  | .eq => some (if a=b then 1 else 0)
  | .ne => some (if a≠b then 1 else 0)
  | .lt => some (if a<b then 1 else 0)
  | .le => some (if a≤b then 1 else 0)
  | .gt => some (if a>b then 1 else 0)
  | .ge => some (if a≥b then 1 else 0)

theorem result_bounded {m a b v : Nat} (hm : 2 ≤ m)
    (ha : a < m) (hb : b < m) (op : Op)
    (h : eval m op a b = some v) : v < m := by
  cases op with
  | add => simp [eval] at h; rw [← h]; exact Nat.mod_lt _ (by omega)
  | sub => simp [eval] at h; rw [← h]; exact Nat.mod_lt _ (by omega)
  | mul => simp [eval] at h; rw [← h]; exact Nat.mod_lt _ (by omega)
  | div =>
    by_cases hz : b=0
    · simp [eval,hz] at h
    · simp [eval,hz] at h; rw [← h]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  | rem =>
    by_cases hz : b=0
    · simp [eval,hz] at h
    · simp [eval,hz] at h; rw [← h]
      exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)) hb
  | eq => simp [eval] at h; split at h <;> omega
  | ne => simp [eval] at h; split at h <;> omega
  | lt => simp [eval] at h; split at h <;> omega
  | le => simp [eval] at h; split at h <;> omega
  | gt => simp [eval] at h; split at h <;> omega
  | ge => simp [eval] at h; split at h <;> omega

inductive Phase where
  | readLeft | readRight (a : Nat) | write (v : Nat) | halt | fault
  deriving DecidableEq
abbrev Tape := Nat → Nat
abbrev Config := Phase × Tape
def put (t : Tape) (d v : Nat) : Tape := fun i => if i = d then v else t i
def step (m : Nat) (op : Op) (l r d : Nat) (c : Config) : Config :=
  match c.1 with
  | .readLeft => (.readRight (c.2 l), c.2)
  | .readRight a =>
    match eval m op a (c.2 r) with
    | none => (.fault,c.2)
    | some v => (.write v,c.2)
  | .write v => (.halt, put c.2 d v)
  | .halt => c
  | .fault => c

theorem dispatch_success (m l r d v : Nat) (op : Op) (t : Tape)
    (h : eval m op (t l) (t r) = some v) :
    step m op l r d (step m op l r d (step m op l r d (.readLeft,t))) =
      (.halt,put t d v) := by simp [step,h]
theorem dispatch_fault (m l r d : Nat) (op : Op) (t : Tape)
    (h : eval m op (t l) (t r) = none) :
    step m op l r d (step m op l r d (.readLeft,t)) = (.fault,t) := by
  simp [step,h]
theorem write_target (t : Tape) (d v : Nat) : put t d v d = v := by simp [put]
theorem write_other (t : Tape) (d v i : Nat) (h : i ≠ d) : put t d v i = t i := by simp [put,h]
theorem halt_fixed (m l r d : Nat) (op : Op) (t : Tape) :
  step m op l r d (.halt,t) = (.halt,t) := rfl
theorem fault_fixed (m l r d : Nat) (op : Op) (t : Tape) :
  step m op l r d (.fault,t) = (.fault,t) := rfl
theorem division_zero (m a : Nat) : eval m .div a 0 = none := rfl
theorem modulo_zero (m a : Nat) : eval m .rem a 0 = none := rfl
def steps (f : Config → Config) : Nat → Config → Config
  | 0, c => c
  | n+1, c => steps f n (f c)
theorem resume_composition (f : Config → Config) (a b : Nat) (c : Config) :
    steps f (a+b) c = steps f b (steps f a c) := by
  induction a generalizing c with
  | zero => simp [steps]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [steps]
    exact ih (f c)
theorem budget_decreases (remaining charge : Nat) (h : 0 < charge ∧ charge ≤ remaining) :
    remaining - charge < remaining := by omega
#print axioms resume_composition
#print axioms budget_decreases
#print axioms result_bounded
#print axioms dispatch_success
#print axioms dispatch_fault
#print axioms write_target
#print axioms write_other
#print axioms halt_fixed
#print axioms fault_fixed
#print axioms division_zero
#print axioms modulo_zero
end GLanguage

import Std
namespace DSeed
abbrev Tape := Int → Nat
abbrev Rules := Nat → Nat → Option (Nat × Nat × Int)
structure Config where
  q : Nat
  h : Int
  tape : Tape
def write (t : Tape) (h : Int) (v : Nat) : Tape := fun i => if i=h then v else t i
def shiftTape (a : Int) (t : Tape) : Tape := fun i => t (i-a)
def shift (a : Int) (c : Config) : Config := ⟨c.q,c.h+a,shiftTape a c.tape⟩
def step (r : Rules) (c : Config) : Config :=
  match r c.q (c.tape c.h) with
  | none => c
  | some (q,v,d) => ⟨q,c.h+d,write c.tape c.h v⟩
def halted (r : Rules) (c : Config) : Prop := r c.q (c.tape c.h) = none
theorem shifted_read (a h : Int) (t : Tape) : shiftTape a t (h+a) = t h := by
  simp [shiftTape]
theorem shifted_write (a h : Int) (v : Nat) (t : Tape) :
    shiftTape a (write t h v) = write (shiftTape a t) (h+a) v := by
  funext i
  by_cases e : i-a=h
  · have e' : i=h+a := by omega
    simp [shiftTape,write,e,e']
  · have e' : i ≠ h+a := by omega
    simp [shiftTape,write,e,e']
theorem shifted_step (a : Int) (r : Rules) (c : Config) :
    shift a (step r c) = step r (shift a c) := by
  cases c with
  | mk q h t =>
    cases e : r q (t h) with
    | none => simp [step,shift,shifted_read,e]
    | some x =>
      rcases x with ⟨q',v,d⟩
      simp [step,shift,shifted_read,e,shifted_write,Int.add_assoc,Int.add_left_comm,Int.add_comm]
theorem shifted_halt (a : Int) (r : Rules) (c : Config) :
    halted r (shift a c) ↔ halted r c := by
  simp [halted,shift,shifted_read]
def run (r : Rules) : Nat → Config → Config
  | 0,c => c
  | n+1,c => run r n (step r c)
theorem shift_run (a : Int) (r : Rules) (n : Nat) (c : Config) :
    shift a (run r n c) = run r n (shift a c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [ih,shifted_step]
theorem run_concat (r : Rules) (m n : Nat) (c : Config) :
    run r (m+n) c = run r n (run r m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [run]
    exact ih (step r c)
theorem halt_fixed (r : Rules) (c : Config) (h : halted r c) : step r c = c := by
  simp [halted] at h
  simp [step,h]
theorem total_budget_strict (remaining charge : Nat) (h : 0<charge ∧ charge≤remaining) :
    remaining-charge<remaining := by omega
#print axioms shifted_read
#print axioms shifted_write
#print axioms shifted_step
#print axioms shifted_halt
#print axioms shift_run
#print axioms run_concat
#print axioms halt_fixed
#print axioms total_budget_strict
end DSeed

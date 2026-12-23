import CDR
import CAR
import APR
import SAIT
import HAIT
namespace CER
abbrev Event (n : Nat) := SAIT.Principal × SAIT.Action n
abbrev Local := DOmega.Principal × Option (DOmega.Action 1)

def compact : List Local → List Local
  | [] => []
  | (_, none)::xs => compact xs
  | (p, some a)::xs => (p, some a)::compact xs

def projection (i : Fin n) (xs : List (Event n)) := compact (APR.mapped i xs)

def stops : List (Event n) → List SAIT.Principal
  | [] => []
  | (p, .stop)::xs => p::stops xs
  | (_, .local _ _)::xs => stops xs

def broadcast (ps : List SAIT.Principal) : List (Event n) := ps.map (fun p => (p, .stop))

def stopFold (z : Bool) : List SAIT.Principal → Bool
  | [] => z
  | p::ps => stopFold (CDR.stopBit z p (SAIT.Action.stop : SAIT.Action 0)) ps

theorem compact_run (s : DOmega.State 1) (xs : List Local) :
    APR.run s (compact xs) = APR.run s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    cases a with
    | none => exact ih s
    | some a => exact ih (APR.advance s p (some a))

theorem projected_run (s : SAIT.State n) (i : Fin n) (xs : List (Event n)) :
    APR.project (SAIT.run s xs) i = APR.run (APR.project s i) (projection i xs) := by
  rw [projection, compact_run]
  exact APR.sequence s i xs

theorem stop_boundary (s : SAIT.State n) (xs : List (Event n)) :
    (SAIT.run s xs).stopped = stopFold s.stopped (stops xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    cases a with
    | stop =>
      simp only [SAIT.run, stops, stopFold, ih, CDR.stop_step]
      cases p <;> rfl
    | «local» j op =>
      simp only [SAIT.run, stops, ih, CDR.stop_step, CDR.stopBit]

theorem stops_broadcast (ps : List SAIT.Principal) :
    stops (broadcast ps : List (Event n)) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => change p :: stops (broadcast ps : List (Event n)) = p :: ps; rw [ih]

theorem zero_reconstruct (xs : List (Event 0)) : broadcast (stops xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    cases a with
    | stop => change (p, SAIT.Action.stop) :: broadcast (stops xs) = (p, SAIT.Action.stop) :: xs; rw [ih]
    | «local» j op => exact Fin.elim0 j

theorem local_commute (s : SAIT.State n) (p q : SAIT.Principal) (i j : Fin n)
    (a b : SAIT.Op) (h : i ≠ j) :
    SAIT.step (SAIT.step s p (.local i a)) q (.local j b) =
    SAIT.step (SAIT.step s q (.local j b)) p (.local i a) := by
  apply CAR.encode_injective
  apply Prod.ext
  · simp [CAR.encode, CDR.stop_step, CDR.stopBit]
  · funext k
    change APR.project (SAIT.step (SAIT.step s p (.local i a)) q (.local j b)) k =
      APR.project (SAIT.step (SAIT.step s q (.local j b)) p (.local i a)) k
    by_cases hi : k = i
    · subst k
      rw [APR.other_task _ q i j b h, APR.single_step s p (.local i a) i,
        APR.single_step (SAIT.step s q (.local j b)) p (.local i a) i,
        APR.other_task s q i j b h]
    · by_cases hj : k = j
      · subst k
        rw [APR.other_task _ p j i a hi,
          APR.single_step (SAIT.step s p (.local i a)) q (.local j b) j,
          APR.other_task s p j i a hi, APR.single_step s q (.local j b) j]
      · rw [APR.other_task _ q k j b hj, APR.other_task s p k i a hi,
          APR.other_task _ p k i a hi, APR.other_task s q k j b hj]

def equivalent (xs ys : List (Event n)) : Prop :=
  stops xs = stops ys ∧ ∀ i, projection i xs = projection i ys

theorem global_consistency (s : SAIT.State n) (xs ys : List (Event n)) (h : equivalent xs ys) :
    SAIT.run s xs = SAIT.run s ys := by
  apply CAR.encode_injective
  apply Prod.ext
  · change (SAIT.run s xs).stopped = (SAIT.run s ys).stopped
    rw [stop_boundary, stop_boundary, h.1]
  · funext i
    change APR.project (SAIT.run s xs) i = APR.project (SAIT.run s ys) i
    rw [projected_run, projected_run, h.2 i]

theorem reconstructed_consistency (s : SAIT.State n) (xs ys : List (Event n)) (h : equivalent xs ys) :
    CAR.decode (CDR.liftRun (CAR.encode s) xs) = CAR.decode (CDR.liftRun (CAR.encode s) ys) := by
  rw [CDR.reconstruct, CDR.reconstruct]
  exact global_consistency s xs ys h

theorem equivalent_safe (s : SAIT.State n) (xs ys : List (Event n)) (h : equivalent xs ys)
    (hs : SAIT.Safe s) : SAIT.Safe (SAIT.run s ys) := by
  rw [← global_consistency s xs ys h]
  exact SAIT.run_safe s xs hs

#print axioms compact_run
#print axioms projected_run
#print axioms stop_boundary
#print axioms stops_broadcast
#print axioms zero_reconstruct
#print axioms local_commute
#print axioms global_consistency
#print axioms reconstructed_consistency
#print axioms equivalent_safe
end CER

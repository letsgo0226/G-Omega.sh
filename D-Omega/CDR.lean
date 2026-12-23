import CAR
import APR
import SAIT
import HAIT
namespace CDR

def stopBit (z : Bool) (p : SAIT.Principal) (a : SAIT.Action n) : Bool :=
  match a, p with
  | .stop, .human => true
  | _, _ => z

def liftStep (f : CAR.Family n) (p : SAIT.Principal) (a : SAIT.Action n) : CAR.Family n :=
  (stopBit f.1 p a, fun i => APR.advance (f.2 i) (APR.principal p) (APR.translate i a))

def liftRun (f : CAR.Family n) : List (SAIT.Principal × SAIT.Action n) → CAR.Family n
  | [] => f
  | (p,a)::rest => liftRun (liftStep f p a) rest

theorem stop_step (s : SAIT.State n) (p : SAIT.Principal) (a : SAIT.Action n) :
    (SAIT.step s p a).stopped = stopBit s.stopped p a := by
  cases a <;> cases p <;> cases hz : s.stopped <;> simp [SAIT.step, SAIT.permit, stopBit, hz]
  all_goals rename_i op
  all_goals cases op <;> simp [SAIT.permit, hz]

theorem step_commute (s : SAIT.State n) (p : SAIT.Principal) (a : SAIT.Action n) :
    liftStep (CAR.encode s) p a = CAR.encode (SAIT.step s p a) := by
  apply Prod.ext
  · exact (stop_step s p a).symm
  · funext i
    exact (APR.single_step s p a i).symm

theorem step_compatible (f : CAR.Family n) (h : CAR.compatible f) (p : SAIT.Principal) (a : SAIT.Action n) :
    CAR.compatible (liftStep f p a) := by
  rw [← CAR.encode_decode f h, step_commute]
  exact CAR.encode_compatible _

theorem run_commute (s : SAIT.State n) (xs : List (SAIT.Principal × SAIT.Action n)) :
    liftRun (CAR.encode s) xs = CAR.encode (SAIT.run s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨p,a⟩
    simp only [liftRun, SAIT.run]
    rw [step_commute, ih]

theorem run_compatible (f : CAR.Family n) (h : CAR.compatible f) (xs : List (SAIT.Principal × SAIT.Action n)) :
    CAR.compatible (liftRun f xs) := by
  rw [← CAR.encode_decode f h, run_commute]
  exact CAR.encode_compatible _

theorem reconstruct (s : SAIT.State n) (xs : List (SAIT.Principal × SAIT.Action n)) :
    CAR.decode (liftRun (CAR.encode s) xs) = SAIT.run s xs := by
  rw [run_commute, CAR.decode_encode]

theorem local_sequence (f : CAR.Family n) (xs : List (SAIT.Principal × SAIT.Action n)) (i : Fin n) :
    (liftRun f xs).2 i = APR.run (f.2 i) (APR.mapped i xs) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨p,a⟩
    simp only [liftRun, APR.mapped, List.map_cons, APR.run]
    rw [ih]
    rfl

theorem zero_human_stop (z : Bool) :
    (liftStep (CAR.encode (CAR.emptyState z)) .human .stop).1 = true := by rfl

theorem zero_assistant_stop (z : Bool) :
    (liftStep (CAR.encode (CAR.emptyState z)) .assistant .stop).1 = z := by rfl

theorem reconstructed_safe (s : SAIT.State n) (xs : List (SAIT.Principal × SAIT.Action n)) (h : SAIT.Safe s) :
    SAIT.Safe (CAR.decode (liftRun (CAR.encode s) xs)) := by
  rw [reconstruct]
  exact SAIT.run_safe s xs h

theorem local_safe (f : CAR.Family n) (h : CAR.compatible f)
    (hs : ∀ i, DOmega.Safe (f.2 i)) (xs : List (SAIT.Principal × SAIT.Action n)) :
    ∀ i, DOmega.Safe ((liftRun f xs).2 i) := by
  have hsafe : SAIT.Safe (CAR.decode f) := by
    apply (CAR.safe_iff _).2
    intro i
    have he := congrArg (fun g : CAR.Family n => g.2 i) (CAR.encode_decode f h)
    change APR.project (CAR.decode f) i = f.2 i at he
    rw [he]
    exact hs i
  rw [← CAR.encode_decode f h, run_commute]
  exact (CAR.safe_iff _).1 (SAIT.run_safe _ xs hsafe)

#print axioms stop_step
#print axioms step_commute
#print axioms step_compatible
#print axioms run_commute
#print axioms run_compatible
#print axioms reconstruct
#print axioms local_sequence
#print axioms zero_human_stop
#print axioms zero_assistant_stop
#print axioms reconstructed_safe
#print axioms local_safe
end CDR

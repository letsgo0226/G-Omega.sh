import APR
import HAIT
import SAIT
namespace CAR

def unphase : DOmega.Status → SAIT.Phase
  | .idle => .idle | .pending => .pending | .done => .done | .cancelled => .cancelled

theorem unphase_phase (p : SAIT.Phase) : unphase (APR.phase p) = p := by cases p <;> rfl
theorem phase_unphase (p : DOmega.Status) : APR.phase (unphase p) = p := by cases p <;> rfl

theorem finOne (k : Fin 1) : k = 0 := by
  apply Fin.ext
  have h := k.isLt
  change k.val = 0
  omega

abbrev Family (n : Nat) := Bool × (Fin n → DOmega.State 1)
def encode (s : SAIT.State n) : Family n := (s.stopped, APR.project s)
def compatible (f : Family n) : Prop := ∀ i, (f.2 i).stopped = f.1
def decode (f : Family n) : SAIT.State n :=
  ⟨f.1, fun i => ⟨(f.2 i).consent, unphase ((f.2 i).task 0)⟩⟩

theorem encode_compatible (s : SAIT.State n) : compatible (encode s) := by
  intro i
  rfl

theorem decode_encode (s : SAIT.State n) : decode (encode s) = s := by
  cases s with
  | mk z cells =>
    simp only [decode, encode, APR.project, unphase_phase]
    congr 1
    funext i
    cases cells i <;> rfl

theorem encode_decode (f : Family n) (h : compatible f) : encode (decode f) = f := by
  rcases f with ⟨z, p⟩
  change (z, fun i => APR.project (decode (z,p)) i) = (z,p)
  congr 1
  funext i
  have hz : (p i).stopped = z := h i
  change DOmega.State.mk (p i).consent z (fun _ => APR.phase (unphase ((p i).task 0))) = p i
  rw [← hz]
  cases p i with
  | mk c w t =>
    simp only [phase_unphase]
    congr 1
    funext k
    rw [finOne k]

theorem encode_injective (s t : SAIT.State n) (h : encode s = encode t) : s = t := by
  rw [← decode_encode s, ← decode_encode t, h]

theorem compatible_bijection (f : Family n) (h : compatible f) : ∃! s : SAIT.State n, encode s = f := by
  refine ⟨decode f, encode_decode f h, ?_⟩
  intro s hs
  exact encode_injective s (decode f) (hs.trans (encode_decode f h).symm)

theorem projection_injective_nonempty (s t : SAIT.State n) (j : Fin n)
    (h : APR.project s = APR.project t) : s = t := by
  apply encode_injective
  have hz := congrArg DOmega.State.stopped (congrFun h j)
  exact Prod.ext hz h

def emptyState (z : Bool) : SAIT.State 0 := ⟨z, Fin.elim0⟩
theorem zero_counterexample : emptyState false ≠ emptyState true ∧
    APR.project (emptyState false) = APR.project (emptyState true) := by
  constructor
  · intro h
    have hz := congrArg SAIT.State.stopped h
    cases hz
  · funext i
    exact Fin.elim0 i

theorem safe_iff (s : SAIT.State n) : SAIT.Safe s ↔ ∀ i, DOmega.Safe (APR.project s i) := by
  constructor
  · intro h i
    constructor
    · exact fun hz => h.2 hz i
    · intro hc k hp
      have hn := h.1 i hc
      cases ht : (s.cell i).phase <;> simp_all [APR.project, APR.phase]
  · intro h
    constructor
    · intro i hc hp
      have hn := (h i).2 hc (0 : Fin 1)
      apply hn
      simp [APR.project, APR.phase, hp]
    · intro hz i
      exact (h i).1 hz

#print axioms unphase_phase
#print axioms phase_unphase
#print axioms finOne
#print axioms encode_compatible
#print axioms decode_encode
#print axioms encode_decode
#print axioms encode_injective
#print axioms compatible_bijection
#print axioms projection_injective_nonempty
#print axioms zero_counterexample
#print axioms safe_iff
end CAR

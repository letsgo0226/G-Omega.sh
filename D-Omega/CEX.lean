import CER
import CDR
import CAR
import APR
import SAIT
import HAIT
namespace CEX
abbrev Event := CER.Event
abbrev OpEvent := SAIT.Principal × SAIT.Op

def tagged (i : Fin n) (xs : List OpEvent) : List (Event n) :=
  xs.map (fun (p,o) => (p, .local i o))

def block (is : List (Fin n)) (f : Fin n → List OpEvent) : List (Event n) :=
  is.flatMap (fun i => tagged i (f i))

def merge (is : List (Fin n)) : List (Fin n → List OpEvent) → List SAIT.Principal → List (Event n)
  | [], _ => []
  | f::_, [] => block is f
  | f::fs, p::ps => block is f ++ [(p,.stop)] ++ merge is fs ps

def valid (fs : List (Fin n → List OpEvent)) (bs : List SAIT.Principal) : Prop :=
  fs.length = bs.length + 1

theorem stops_append (xs ys : List (Event n)) : CER.stops (xs ++ ys) = CER.stops xs ++ CER.stops ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    cases a <;> simp [CER.stops, ih]

theorem tagged_stops (i : Fin n) (xs : List OpEvent) : CER.stops (tagged i xs) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,o⟩
    simp [tagged, CER.stops] at ih ⊢
    exact ih

theorem block_stops (is : List (Fin n)) (f : Fin n → List OpEvent) : CER.stops (block is f) = [] := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp [block, stops_append, tagged_stops] at ih ⊢
    exact ih

theorem merge_stops (is : List (Fin n)) (fs : List (Fin n → List OpEvent)) (bs : List SAIT.Principal)
    (h : valid fs bs) : CER.stops (merge is fs bs) = bs := by
  induction bs generalizing fs with
  | nil =>
    cases fs with
    | nil => simp [valid] at h
    | cons f fs => simp [merge, block_stops]
  | cons p ps ih =>
    cases fs with
    | nil => simp [valid] at h
    | cons f fs =>
      have hh : valid fs ps := by simp [valid] at h ⊢; omega
      simp [merge, stops_append, block_stops, CER.stops, ih fs hh]

def witness (bs : List SAIT.Principal) (ls : Fin n → List CER.Local) (xs : List (Event n)) : Prop :=
  CER.stops xs = bs ∧ ∀ i, CER.projection i xs = ls i

-- Constructive sufficient condition: a supplied segmented certificate is checked
-- against the requested projections. Completeness of certificate extraction remains open.
def certified (is : List (Fin n)) (fs : List (Fin n → List OpEvent))
    (bs : List SAIT.Principal) (ls : Fin n → List CER.Local) : Prop :=
  valid fs bs ∧ ∀ i, CER.projection i (merge is fs bs) = ls i

theorem certified_exists (is : List (Fin n)) (fs : List (Fin n → List OpEvent))
    (bs : List SAIT.Principal) (ls : Fin n → List CER.Local) (h : certified is fs bs ls) :
    ∃ xs, witness bs ls xs := by
  exact ⟨merge is fs bs, merge_stops is fs bs h.1, h.2⟩

theorem zero_exists (bs : List SAIT.Principal) (ls : Fin 0 → List CER.Local) :
    ∃ xs, witness bs ls xs := by
  refine ⟨CER.broadcast bs, CER.stops_broadcast bs, ?_⟩
  intro i
  exact Fin.elim0 i

theorem final_unique (s : SAIT.State n) (bs : List SAIT.Principal) (ls : Fin n → List CER.Local)
    (xs ys : List (Event n)) (hx : witness bs ls xs) (hy : witness bs ls ys) :
    SAIT.run s xs = SAIT.run s ys := by
  apply CER.global_consistency
  exact ⟨hx.1.trans hy.1.symm, fun i => (hx.2 i).trans (hy.2 i).symm⟩

theorem certified_unique (s : SAIT.State n) (is : List (Fin n)) (fs : List (Fin n → List OpEvent))
    (bs : List SAIT.Principal) (ls : Fin n → List CER.Local) (h : certified is fs bs ls) :
    ∃ t : SAIT.State n, (∃ xs, witness bs ls xs ∧ SAIT.run s xs = t) ∧
      ∀ ys, witness bs ls ys → SAIT.run s ys = t := by
  obtain ⟨xs,hx⟩ := certified_exists is fs bs ls h
  exact ⟨SAIT.run s xs, ⟨xs,hx,rfl⟩, fun ys hy => final_unique s bs ls ys xs hy hx⟩

#print axioms stops_append
#print axioms tagged_stops
#print axioms block_stops
#print axioms merge_stops
#print axioms certified_exists
#print axioms zero_exists
#print axioms final_unique
#print axioms certified_unique

-- Independent segmented input representation; no global projection in the premise.
def localBlock (xs : List OpEvent) : List CER.Local :=
  CER.projection (0 : Fin 1) (tagged 0 xs)

def localMerge (i : Fin n) : List (Fin n → List OpEvent) → List SAIT.Principal → List CER.Local
  | [], _ => []
  | f::_, [] => localBlock (f i)
  | f::fs, p::ps => localBlock (f i) ++ [(APR.principal p, some .stop)] ++ localMerge i fs ps

def indices (n : Nat) : List (Fin n) := List.ofFn id

theorem indices_once (i : Fin n) : (indices n).filter (fun j => j == i) = [i] := by
  have aux : ∀ (m : Nat) (f : Fin m → Fin n) (k : Fin m),
      (∀ a b, f a = f b → a = b) →
      (List.ofFn f).filter (fun j => j == f k) = [f k] := by
    intro m
    induction m with
    | zero =>
      intro f k hf
      exact Fin.elim0 k
    | succ m ih =>
      intro f k hf
      refine Fin.cases ?_ (fun t => ?_) k
      · have hz : (List.ofFn (fun j : Fin m => f j.succ)).filter
            (fun j => j == f 0) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro a ha
          obtain ⟨j, hj⟩ := List.mem_ofFn.mp ha
          have hne : a ≠ f 0 := by
            intro e
            have he : j.succ = (0 : Fin (m+1)) := hf _ _ (hj.trans e)
            exact Fin.succ_ne_zero j he
          simp [hne]
        simp [List.ofFn_succ, hz]
      · have hne : f 0 ≠ f t.succ := by
          intro e
          exact Fin.succ_ne_zero t (hf _ _ e.symm)
        have ht := ih (fun j : Fin m => f j.succ) t
          (fun a b e => Fin.ext (by
            have he := congrArg Fin.val (hf _ _ e)
            simp at he
            omega))
        simp [List.ofFn_succ, hne, ht]
  exact aux n id i (fun _ _ h => h)

theorem compact_append (xs ys : List CER.Local) :
    CER.compact (xs ++ ys) = CER.compact xs ++ CER.compact ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    cases a <;> simp [CER.compact, ih]

theorem projection_append (i : Fin n) (xs ys : List (Event n)) :
    CER.projection i (xs ++ ys) = CER.projection i xs ++ CER.projection i ys := by
  simp [CER.projection, APR.mapped, List.map_append, compact_append]

theorem tagged_projection (i j : Fin n) (xs : List OpEvent) :
    CER.projection i (tagged j xs) = if i = j then localBlock xs else [] := by
  induction xs with
  | nil => simp [tagged, CER.projection, APR.mapped, CER.compact, localBlock]
  | cons x xs ih =>
    rcases x with ⟨p,o⟩
    by_cases h : i = j <;> cases o <;>
      simp [tagged, CER.projection, APR.mapped, APR.translate, CER.compact, localBlock, h] at ih ⊢
    all_goals simp_all

theorem block_projection (is : List (Fin n)) (i : Fin n) (f : Fin n → List OpEvent) :
    CER.projection i (block is f) = (is.filter (fun j => j == i)).flatMap (fun _ => localBlock (f i)) := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    by_cases h : i = j
    · subst j
      simp [block, projection_append, tagged_projection] at ih ⊢
      exact ih
    · have h' : j ≠ i := Ne.symm h
      simp [block, projection_append, tagged_projection, h, h'] at ih ⊢
      exact ih

theorem merge_projection (is : List (Fin n)) (i : Fin n)
    (hi : is.filter (fun j => j == i) = [i])
    (fs : List (Fin n → List OpEvent)) (bs : List SAIT.Principal) :
    CER.projection i (merge is fs bs) = localMerge i fs bs := by
  induction bs generalizing fs with
  | nil =>
    cases fs with
    | nil => rfl
    | cons f fs => simp [merge, localMerge, block_projection, hi]
  | cons p ps ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      have hs : CER.projection i [(p, SAIT.Action.stop)] = [(APR.principal p, some .stop)] := by rfl
      simp only [merge, localMerge, projection_append, block_projection, hi, List.flatMap_cons, List.flatMap_nil, List.append_nil, hs, ih]

def segmentedCompatible (fs : List (Fin n → List OpEvent)) (bs : List SAIT.Principal)
    (ls : Fin n → List CER.Local) : Prop :=
  valid fs bs ∧ ∀ i, localMerge i fs bs = ls i

theorem segmented_exists (fs : List (Fin n → List OpEvent)) (bs : List SAIT.Principal)
    (ls : Fin n → List CER.Local) (h : segmentedCompatible fs bs ls) :
    ∃ xs, witness bs ls xs := by
  refine ⟨merge (indices n) fs bs, merge_stops _ _ _ h.1, ?_⟩
  intro i
  exact (merge_projection _ i (indices_once i) fs bs).trans (h.2 i)

theorem segmented_unique (s : SAIT.State n) (fs : List (Fin n → List OpEvent))
    (bs : List SAIT.Principal) (ls : Fin n → List CER.Local) (h : segmentedCompatible fs bs ls) :
    ∃ t : SAIT.State n, (∃ xs, witness bs ls xs ∧ SAIT.run s xs = t) ∧
      ∀ ys, witness bs ls ys → SAIT.run s ys = t := by
  obtain ⟨xs,hx⟩ := segmented_exists fs bs ls h
  exact ⟨SAIT.run s xs, ⟨xs,hx,rfl⟩, fun ys hy => final_unique s bs ls ys xs hy hx⟩

#print axioms indices_once
#print axioms compact_append
#print axioms projection_append
#print axioms tagged_projection
#print axioms block_projection
#print axioms merge_projection
#print axioms segmented_exists
#print axioms segmented_unique

end CEX

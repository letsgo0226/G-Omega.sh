import Mathlib
open scoped BigOperators
namespace GOmegaFiniteEntropy

noncomputable def term (p : ℝ) := -(p * (Real.log p / Real.log 2))
noncomputable def H {α : Type} (s : Finset α) (p : α → ℝ) : ℝ :=
  ∑ a ∈ s, term (p a)

theorem entropy_reindex {α β : Type} (s : Finset α) (e : α ↪ β)
    (p : α → ℝ) (q : β → ℝ) (h : ∀ a ∈ s, q (e a) = p a) :
    H (s.map e) q = H s p := by
  unfold H
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  rw [h a ha]

theorem term_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ term p := by
  have hlog := Real.log_nonpos h0 h1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold term
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h0 (div_nonpos_of_nonpos_of_nonneg hlog hl2.le))

theorem term_zero_iff (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    term p = 0 ↔ p = 0 ∨ p = 1 := by
  constructor
  · intro hz
    by_contra hn
    push_neg at hn
    have hp : 0 < p := lt_of_le_of_ne h0 (Ne.symm hn.1)
    have hlt : p < 1 := lt_of_le_of_ne h1 hn.2
    have hlog := Real.log_neg hp hlt
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hneg := mul_neg_of_pos_of_neg hp (div_neg_of_neg_of_pos hlog hl2)
    unfold term at hz
    linarith
  · rintro (rfl | rfl) <;> simp [term]

theorem entropy_zero_iff_binary {α : Type} (s : Finset α) (p : α → ℝ)
    (h : ∀ a ∈ s, 0 ≤ p a ∧ p a ≤ 1) :
    H s p = 0 ↔ ∀ a ∈ s, p a = 0 ∨ p a = 1 := by
  unfold H
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a ha => term_nonneg (p a) (h a ha).1 (h a ha).2)]
  exact forall_congr' (fun a => imp_congr_right (fun ha => term_zero_iff (p a) (h a ha).1 (h a ha).2))

theorem entropy_zero_iff_unique {n : Nat} (p : Fin n → ℝ)
    (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    H Finset.univ p = 0 ↔ ∃ a : Fin n, ∀ i, p i = if i = a then 1 else 0 := by
  classical
  have hb : ∀ a ∈ (Finset.univ : Finset (Fin n)), 0 ≤ p a ∧ p a ≤ 1 := by
    intro a ha
    refine ⟨hn a, ?_⟩
    have hl : p a ≤ ∑ i, p i := Finset.single_le_sum (fun i _ => hn i) ha
    rwa [ht] at hl
  rw [entropy_zero_iff_binary Finset.univ p hb]
  constructor
  · intro h
    have he : ∀ i : Fin n, p i = 0 ∨ p i = 1 := fun i => h i (Finset.mem_univ i)
    have ha : ∃ a, p a = 1 := by
      by_contra hn1
      push_neg at hn1
      have hzero : ∀ i, p i = 0 := fun i => (he i).resolve_right (hn1 i)
      simp [hzero] at ht
    obtain ⟨a, ha⟩ := ha
    have hr : ∑ i ∈ (Finset.univ.erase a : Finset (Fin n)), p i = 0 := by
      have ht' := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n))) p (Finset.mem_univ a)
      rw [ht, ha] at ht'
      linarith
    refine ⟨a, ?_⟩
    intro i
    by_cases hi : i = a
    · subst i; simp [ha]
    · have hm : i ∈ (Finset.univ.erase a : Finset (Fin n)) := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hl := Finset.single_le_sum (fun j _ => hn j) hm (f := p)
      rw [hr] at hl
      simp [hi, le_antisymm hl (hn i)]
  · rintro ⟨a, h⟩ i _
    by_cases hi : i = a
    · exact Or.inr (by simpa [hi] using h i)
    · exact Or.inl (by simpa [hi] using h i)
#print axioms entropy_reindex
#print axioms term_nonneg
#print axioms term_zero_iff
#print axioms entropy_zero_iff_binary
#print axioms entropy_zero_iff_unique
end GOmegaFiniteEntropy

namespace GOmegaFiniteEntropy
noncomputable def uniformTwo (_ : Fin 2) : ℝ := 1 / 2

theorem uniformTwo_total : ∑ i, uniformTwo i = 1 := by
  simp [Fin.sum_univ_two, uniformTwo]

theorem term_half : term (1 / 2) = 1 / 2 := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hd : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  unfold term
  rw [hd]
  field_simp

theorem uniformTwo_entropy : H Finset.univ uniformTwo = 1 := by
  unfold H
  rw [Fin.sum_univ_two]
  simp only [uniformTwo, term_half]
  norm_num

noncomputable def identityMass (g : String) (x : String) : ℝ :=
  ∑ i : Fin 2, if x = g then uniformTwo i else 0

theorem identity_and_diverse (g : String) :
    H {g} (identityMass g) = 0 ∧ H Finset.univ uniformTwo = 1 := by
  constructor
  · have h : identityMass g g = 1 := by
      simp only [identityMass, if_pos rfl]
      exact uniformTwo_total
    simp [H, h, term]
  · exact uniformTwo_entropy

#print axioms uniformTwo_total
#print axioms term_half
#print axioms uniformTwo_entropy
#print axioms identity_and_diverse
end GOmegaFiniteEntropy

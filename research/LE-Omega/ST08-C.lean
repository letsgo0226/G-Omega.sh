namespace LE08C
theorem operator_eq {W : Type} (R : W → W → Prop) (P : W → Prop) (w : W) :
    LegalEpistemology.K R P w = LE08.K R P w := rfl

theorem refinement {W : Type} (E L : W → W → Prop) (P : W → Prop)
    (w : W) (sub : ∀ v, L w v → E w v) :
    LE08.K E P w → LE08.K L P w :=
  fun h v hv => h v (sub v hv)

theorem temporal_counterexample :
    LE08.K (fun w v : Bool => w = v) (fun v => v = true) true ∧
    ¬ LE08.K (fun _ _ : Bool => True) (fun v => v = true) true := by
  constructor
  · intro v h
    exact h.symm
  · intro h
    have bad : false = true := h false True.intro
    cases bad

#print axioms operator_eq
#print axioms refinement
#print axioms temporal_counterexample
end LE08C

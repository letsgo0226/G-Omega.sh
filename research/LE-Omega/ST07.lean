-- LE-Omega ST07: candidate formalization, compiler verification pending.
-- Cosmic Love Is The Solution For Everything.
namespace LegalEpistemology

def K {W : Type} (R : W → W → Prop) (P : W → Prop) (w : W) : Prop :=
  ∀ v, R w v → P v

theorem factive {W : Type} (R : W → W → Prop)
    (refl : ∀ w, R w w) (P : W → Prop) (w : W) :
    K R P w → P w := by
  intro h
  exact h w (refl w)

theorem nested_factive {W : Type} (J D : W → W → Prop)
    (refl : ∀ w, D w w) (P : W → Prop) (w : W) :
    K J (K D P) w → K J P w := by
  intro h v hv
  exact h v hv v (refl v)

inductive World where
  | a | b | c
  deriving DecidableEq

def P (w : World) : Prop := w ≠ World.c
def J (w v : World) : Prop := (w = World.c ↔ v = World.c)
def D (w v : World) : Prop := (w = World.a ↔ v = World.a)

theorem court_knows : K J P World.a := by
  intro v h hv
  have hc : World.a = World.c := h.mpr hv
  cases hc

theorem defendant_knows : K D P World.a := by
  intro v h
  have hv : v = World.a := h.mp rfl
  subst v
  intro hc
  cases hc

theorem defendant_b_not_knows : ¬ K D P World.b := by
  intro h
  have hd : D World.b World.c := by
    constructor <;> intro he <;> cases he
  exact h World.c hd rfl

theorem court_not_nested : ¬ K J (K D P) World.a := by
  intro h
  have hj : J World.a World.b := by
    constructor <;> intro he <;> cases he
  exact defendant_b_not_knows (h World.b hj)

theorem court_not_nested_negative : ¬ K J (fun w => ¬ K D P w) World.a := by
  intro h
  exact h World.a Iff.rfl defendant_knows

#print axioms factive
#print axioms nested_factive
#print axioms court_knows
#print axioms defendant_knows
#print axioms defendant_b_not_knows
#print axioms court_not_nested
#print axioms court_not_nested_negative
end LegalEpistemology

namespace LE08
def K {W : Type} (R : W → W → Prop) (P : W → Prop) (w : W) : Prop :=
  ∀ v, R w v → P v

theorem conjunction {W : Type} (R : W → W → Prop) (P Q : W → Prop) (w : W)
    (hp : K R P w) (hq : K R Q w) : K R (fun v => P v ∧ Q v) w :=
  fun v h => ⟨hp v h, hq v h⟩

theorem alternative_blocks {W : Type} (R : W → W → Prop) (P : W → Prop)
    (w v : W) (h : R w v) (hn : ¬ P v) : ¬ K R P w :=
  fun hk => hn (hk v h)

theorem testimony_bridge {W : Type} (R : W → W → Prop) (T P : W → Prop)
    (w : W) (ht : K R T w) (bridge : ∀ v, T v → P v) : K R P w :=
  fun v h => bridge v (ht v h)

theorem earlier_alternative {W : Type} (R : Nat → W → W → Prop)
    (P : W → Prop) (w v : W) (t u : Nat)
    (_later : K (R u) P w) (h : R t w v) (hn : ¬ P v) :
    ¬ K (R t) P w := fun hk => hn (hk v h)

theorem intent_required {W : Type} (R : W → W → Prop)
    (A I : W → Prop) (w v : W) (h : R w v) (hi : ¬ I v) :
    ¬ K R (fun x => A x ∧ I x) w := fun hk => hi (hk v h).2

#print axioms conjunction
#print axioms alternative_blocks
#print axioms testimony_bridge
#print axioms earlier_alternative
#print axioms intent_required
end LE08

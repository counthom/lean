import Holant.MeasurementRows

/-!
# Multiplication on rays and phases of integral powers

A Mal'tsev operation preserving the multiplication relation forces the quotient
group to commute. For projectively commuting representatives the identities for
integral powers are proved in an arbitrary group with central phase.
-/

namespace Holant.Measurement

/-- Preservation of the multiplication relation on representatives. -/
def PreservesProduct {L G : Type*} [Mul G] (r : L → G) (m : L → L → L → L) : Prop :=
  ∀ a b c a' b' c' x y z,
    r a * r a' = r x → r b * r b' = r y → r c * r c' = r z →
    r (m a b c) * r (m a' b' c') = r (m x y z)

/-- The group law on the quotient is abelian. Choosing a section is sufficient,
so no separate descent of the ternary operation is required. -/
theorem commute_of_malcev {L G : Type*} [Group G] {r : L → G} {m : L → L → L → L}
    (hr : Function.Surjective r) (h₁ : ∀ a b, m a b b = a) (h₂ : ∀ a b, m a a b = b)
    (hp : PreservesProduct r m) (g h : G) : Commute g h := by
  obtain ⟨x, hx⟩ := hr g
  obtain ⟨y, hy⟩ := hr h
  obtain ⟨e, he⟩ := hr 1
  have ha := hp x e e e e y x e y (by simp [he]) (by simp [he]) (by simp [he])
  have hb := hp e e y x e e x e y (by simp [he]) (by simp [he]) (by simp [he])
  rw [h₁, h₂, hx, hy] at ha
  rw [h₂, h₁, hx, hy] at hb
  exact ha.trans hb.symm

section Phases
variable {G : Type*} [Group G] {x y c : G}

theorem twist_swap (h : x * y = c * (y * x)) : y * x = c⁻¹ * (x * y) := by
  rw [h, inv_mul_cancel_left]

theorem twist_zpow_right (h : x * y = c * (y * x)) (hcy : Commute c y) (n : ℤ) :
    x * y ^ n = c ^ n * (y ^ n * x) := by
  have he : SemiconjBy x y (c * y) := by
    change x * y = c * y * x
    rw [mul_assoc, h]
  rw [← mul_assoc, ← hcy.mul_zpow]
  exact he.zpow_right n

theorem twist_zpow_left (h : x * y = c * (y * x)) (hcx : Commute c x) (m : ℤ) :
    x ^ m * y = c ^ m * (y * x ^ m) := by
  have he := twist_swap (twist_zpow_right (twist_swap h) hcx.inv_left m)
  rwa [inv_zpow, inv_inv] at he

theorem twist_zpow (h : x * y = c * (y * x)) (hcx : Commute c x) (hcy : Commute c y)
    (m n : ℤ) : x ^ m * y ^ n = c ^ (m * n) * (y ^ n * x ^ m) := by
  rw [zpow_mul]
  exact twist_zpow_right (twist_zpow_left h hcx m) (hcy.zpow_left m) n

/-- The projective multiplication exponent, with both positive and negative k. -/
theorem twist_product (h : x * y = c * (y * x)) (hcx : Commute c x) (hcy : Commute c y)
    (k : ℤ) : x ^ k * y ^ k = c ^ pairs k * (x * y) ^ k := by
  let L (n : ℤ) := x ^ n * y ^ n
  let R (n : ℤ) := c ^ pairs n * (x * y) ^ n
  have hl (n : ℤ) : L (n + 1) = c ^ n * L n * (x * y) := by
    unfold L
    rw [zpow_add, zpow_add, zpow_one, zpow_one]
    calc
      _ = x ^ n * (x * y ^ n) * y := by simp only [mul_assoc]
      _ = x ^ n * (c ^ n * (y ^ n * x)) * y := by rw [twist_zpow_right h hcy]
      _ = _ := by
        rw [(hcx.zpow_zpow n n).symm.left_comm]
        simp only [mul_assoc]
  have hr (n : ℤ) : R (n + 1) = c ^ n * R n * (x * y) := by
    unfold R
    rw [pairs_succ, add_comm (pairs n), zpow_add, zpow_add, zpow_one]
    simp only [mul_assoc]
  have step (n : ℤ) : L (n + 1) = R (n + 1) ↔ L n = R n := by
    rw [hl, hr, mul_left_inj, mul_right_inj]
  change L k = R k
  induction k using Int.induction_on with
  | zero => simp [L, R, pairs]
  | succ n ih => exact (step n).mpr ih
  | pred n ih => exact (step (-↑n - 1)).mp (by rwa [sub_add_cancel])

end Phases
end Holant.Measurement

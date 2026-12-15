import Holant.MeasurementRepresentation

/-!
# Character sums from a nondegenerate bicharacter

The two orthogonality identities follow by translating a sum. There is no
need to enumerate the full character group. A tuple can be tested at just
one nonidentity coordinate.
-/

namespace Holant.Measurement
noncomputable section

/-- A multiplicative pairing with trivial kernels. -/
structure Pairing (G : Type*) [Group G] where
  χ : G → G → ℂ
  mul_left : ∀ s t u, χ (s * t) u = χ s u * χ t u
  mul_right : ∀ s t u, χ s (t * u) = χ s t * χ s u
  one_left : ∀ t, χ 1 t = 1
  one_right : ∀ s, χ s 1 = 1
  left_kernel : ∀ s, (∀ t, χ s t = 1) → s = 1
  right_kernel : ∀ t, (∀ s, χ s t = 1) → t = 1

namespace Pairing
variable {G : Type*} [Group G] (P : Pairing G)

theorem inv_flip (s t : G) : P.χ s⁻¹ t = P.χ s t⁻¹ := by
  have ha : P.χ s⁻¹ t * P.χ s t = 1 := by rw [← P.mul_left, inv_mul_cancel, P.one_left]
  have hb : P.χ s t * P.χ s t⁻¹ = 1 := by rw [← P.mul_right, mul_inv_cancel, P.one_right]
  exact left_inv_eq_right_inv ha hb

variable [Fintype G]

theorem sum_character_zero (f : G → ℂ) (hm : ∀ x y, f (x * y) = f x * f y)
    (hn : ¬∀ x, f x = 1) : ∑ x, f x = 0 := by
  by_contra h
  apply hn
  intro t
  apply mul_right_cancel₀ h
  rw [one_mul, Finset.mul_sum]
  simp only [← hm]
  exact Equiv.sum_comp (Equiv.mulLeft t) f

theorem row_zero {s : G} (h : s ≠ 1) : ∑ t, P.χ s t = 0 :=
  sum_character_zero _ (P.mul_right s) fun he => h (P.left_kernel _ he)

theorem column_zero {t : G} (h : t ≠ 1) : ∑ s, P.χ s t = 0 :=
  sum_character_zero (fun s => P.χ s t) (fun x y => P.mul_left x y t)
    fun he => h (P.right_kernel _ he)

theorem orthogonal [DecidableEq G] (s u : G) :
    ∑ t, P.χ u t * P.χ s t⁻¹ = if u = s then (Fintype.card G : ℂ) else 0 := by
  simp only [← P.inv_flip, ← P.mul_left]
  by_cases hu : u = s
  · subst u
    simp [P.one_left]
  · have hn : u * s⁻¹ ≠ 1 := fun hh => hu (mul_inv_eq_one.mp hh)
    rw [P.row_zero hn, ite_eq_right_iff.mpr (fun he => (hu he).elim)]

end Pairing

namespace RaySystem
variable {G D : Type*} [CommGroup G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
  (P : RaySystem G D) (J : Type*) [Fintype J] [DecidableEq J]

def tuplePairing : Pairing (J → G) where
  χ s t := ↑(∏ i, P.omega (s i) (t i))
  mul_left s u t := by simp only [Pi.mul_apply, P.omega_mul_left, Finset.prod_mul_distrib,
    Units.val_mul]
  mul_right s u t := by simp only [Pi.mul_apply, P.omega_mul_right, Finset.prod_mul_distrib,
    Units.val_mul]
  one_left t := by simp [P.omega_one_left]
  one_right s := by simp [P.omega_one_right]
  left_kernel s h := by
    funext j
    apply P.kernel_left
    intro x
    have hh := h (Pi.mulSingle j x)
    rw [Finset.prod_eq_single j, Pi.mulSingle_eq_same] at hh
    · exact Units.ext hh
    · intro i _ hi
      rw [Pi.mulSingle_eq_of_ne hi, P.omega_one_right]
    · simp
  right_kernel t h := by
    funext j
    apply P.kernel_right
    intro x
    have hh := h (Pi.mulSingle j x)
    rw [Finset.prod_eq_single j, Pi.mulSingle_eq_same] at hh
    · exact Units.ext hh
    · intro i _ hi
      rw [Pi.mulSingle_eq_of_ne hi, P.omega_one_left]
    · simp

end RaySystem
end
end Holant.Measurement

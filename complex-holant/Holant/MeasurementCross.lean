import Holant.MeasurementAssembly
import Holant.MeasurementResolutions

/-!
# The crossed trace detects commutativity

Two paired gates connected in series followed by exchange and trace
compute the trace of the commutator. Its identity row and column never
vanish. A single classical minor test suffices to rule out any zero entry,
even when the two paired gates carry auxiliary or repeated labels.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section

variable {I G D : Type} {k : Subfield ℂ} {Γ : Menu}
variable {a : Bundle I} {b : Bundle D}

def crossed [Fintype D] (M : Sq (D × D)) : ℂ := ∑ x, M x x.swap

theorem Copies.nonvanishing [Fintype I] [DecidableEq I] {C : I × I → ℂ}
    (hc : Copies k Γ a) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (ht : Draw k Γ (a ⊙ₕ a) C) (e i j : I)
    (h₁ : C (e, e) ≠ 0) (h₂ : C (i, e) ≠ 0) (h₃ : C (e, j) ≠ 0) : C (i, j) ≠ 0 := by
  let M : Sq I := of fun r s => ((‖C (r,s)‖ ^ 2 : ℝ) : ℂ)
  obtain ⟨Δ, t, hm⟩ := (hc.product hc).norm_square ht hk
  have hu : Has k Δ a M := (hc.keep t).linearize hm
  have hp (r s) : 0 ≤ M r s := Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩
  have he (r s) : M r s ≠ 0 ↔ C (r,s) ≠ 0 := by simp [M]
  have hh := (hc.keep t).row_minor (hq.later t.reach) hu hp e i e
    ((he _ _).mpr h₁) ((he _ _).mpr h₂) j
  apply (he _ _).mp
  intro hz
  exact mul_ne_zero ((he _ _).mpr h₂) ((he _ _).mpr h₃) (by rw [← hh, hz, mul_zero])

variable [Fintype D]

theorem Exposed.crossed {F : I → Sq (D × D)} (h : Exposed k Γ a (b ⊙ₕ b) F) :
    Draw k Γ a (fun i => crossed (F i)) :=
  Draw.trace (i := b ⊙ₕ b)
    (Draw.perm (.prod (.refl _) (.prod (.refl _) (.comm _ _))) h)

theorem crossed_kronecker (M N : Sq D) : crossed (M ⊗ₖ N) = (M * N).trace := by
  rw [crossed, Fintype.sum_prod_type, trace]
  simp only [diag_apply, mul_apply, kroneckerMap_apply, Prod.swap_prod_mk]

variable [DecidableEq D]

theorem crossed_gate (U : RayMatrix D) : crossed (gateOf U) = Fintype.card D := by
  rw [gateOf, crossed_kronecker, ← Units.val_mul, mul_inv_cancel, Units.val_one, trace_one]

theorem crossed_product (U V : RayMatrix D) :
    crossed (gateOf U * gateOf V) = (U * V * U⁻¹ * V⁻¹).val.trace := by
  rw [gateOf, gateOf, ← mul_kronecker_mul, crossed_kronecker, ← Matrix.mul_assoc,
    ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]

namespace RaySystem
section
variable [Group G] [Fintype G] (P : RaySystem G D)

theorem crossed_zero {x y : G} (hne : x * y ≠ y * x) :
    crossed (gateOf (P.U x) * gateOf (P.U y)) = 0 := by
  rw [crossed_product, mul_assoc (P.U x * P.U y), ← _root_.mul_inv_rev,
    P.mul x y, P.mul y x, _root_.mul_inv_rev, ← map_inv,
    ← (scale_commutes _ (P.U (y * x))⁻¹).eq, Units.val_mul, scale_val_mul, scale_val_mul,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, P.trace_orthogonal hne,
    smul_zero, smul_zero]

variable [Fintype I] [DecidableEq I] [Nonempty D]

/-- Every projective letter need only occur at one of the physical labels. -/
theorem abelian {F : I → Sq (D × D)} (h : Exposed k Γ a (b ⊙ₕ b) F)
    (hc : Copies k Γ a) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (hr : ∀ g, ∃ i, F i = gateOf (P.U g)) (x y : G) : x * y = y * x := by
  obtain ⟨e, he⟩ := hr 1
  obtain ⟨i, hi⟩ := hr x
  obtain ⟨j, hj⟩ := hr y
  have he' : F e = 1 := by rw [he, P.one, gateOf, inv_one, Units.val_one, one_kronecker_one]
  have hd : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₀ : crossed (1 : Sq (D × D)) = Fintype.card D := by rw [← he', he, crossed_gate]
  have ht := hc.nonvanishing hq hk (h.product h).crossed e i j
    (by rw [he', Matrix.mul_one, h₀]; exact hd)
    (by rw [he', Matrix.mul_one, hi, crossed_gate]; exact hd)
    (by rw [he', Matrix.one_mul, hj, crossed_gate]; exact hd)
  by_contra hn
  exact ht (by rw [hi, hj, P.crossed_zero hn])

end

variable [CommGroup G] [Fintype G] [Nonempty D] (P : RaySystem G D)

/-- The same diagram, up to a common scalar, gives the bicharacter. -/
theorem bicharacter {a : Bundle G} (h : Exposed k Γ a (b ⊙ₕ b) (fun g => gateOf (P.U g))) :
    Draw k Γ (a ⊙ₕ a) (fun p => (P.omega p.1 p.2 : ℂ)) := by
  apply Draw.without_change
    (Draw.scale _ (k.inv_mem (natCast_mem k (Fintype.card D))) (h.product h).crossed)
  rintro ⟨x, y⟩
  have hd : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [crossed_product, P.commutator, scale_val, trace_smul, trace_one, smul_eq_mul]
  rw [_root_.mul_comm (P.omega x y : ℂ), inv_mul_cancel_left₀ hd]

end RaySystem
end
end Holant.Measurement

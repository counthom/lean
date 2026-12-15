import Holant.MeasurementRefinement
import Holant.Nonnegative

/-!
# From the menu exclusion to the Gram test

The existing classical-label construction gives a two-by-two minor of
the Gram matrix of columns that meet. Equality in the column inequality
makes every minor on these columns vanish. Applied to the trace table of
the positive products this gives the input for the one-copy refinement.
-/

namespace Holant.Measurement
open Matrix
open scoped ComplexOrder
noncomputable section

variable {I A D : Type} [Fintype I]

/-- Equality in the column inequality, used for real nonnegative tables. -/
theorem column_minor {v w : I → ℂ} (hv : star v = v) (hw : star w = w)
    (hn : v ≠ 0) (h : (v ⬝ᵥ v) * (w ⬝ᵥ w) = (v ⬝ᵥ w) * (w ⬝ᵥ v)) (r s : I) :
    v r * w s = w r * v s := by
  let a := v ⬝ᵥ v
  let b := v ⬝ᵥ w
  let z := a • w - b • v
  have ha : a ≠ 0 := by
    intro hz
    exact hn (dotProduct_star_self_eq_zero.mp (by rw [hv]; exact hz))
  have hzv : v ⬝ᵥ z = 0 := by
    rw [show z = a • w - b • v from rfl, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm a b)
  have hzw : w ⬝ᵥ z = 0 := by
    rw [show z = a • w - b • v from rfl, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact sub_eq_zero.mpr h
  have hz : z = 0 := by
    apply dotProduct_star_self_eq_zero.mp
    have hs : star z = (star a) • w - (star b) • v := by
      simp only [z, star_sub, star_smul, hw, hv]
    rw [hs, sub_dotProduct, smul_dotProduct, smul_dotProduct, hzv, hzw, smul_zero,
      smul_zero, sub_zero]
  have he (i : I) : a * w i = b * v i :=
    congrFun (sub_eq_zero.mp (show a • w - b • v = 0 from hz)) i
  apply mul_left_cancel₀ ha
  calc
    _ = v r * (a * w s) := by ring
    _ = a * w r * v s := by rw [he, he]; ring
    _ = _ := mul_assoc _ _ _

variable {k : Subfield ℂ} {Γ : Menu} {n : ℕ} {a : Bundle A} {p : I → Sq A}
variable [Nonempty I] [DecidableEq I]

theorem overlap_minor (h : Labels k Γ n a p) (hq : NoQ k Γ) {M : Sq I}
    (hm : ClassicalTable k Γ n M) (hp : ∀ i j, 0 ≤ M i j)
    (w x y : I) (hx : M w x ≠ 0) (hy : M w y ≠ 0) (r s : I) :
    M r x * M s y = M r y * M s x := by
  let v (i : I) := fun j => M j i
  have hs (i : I) : star (v i) = v i :=
    funext fun j => (IsSelfAdjoint.of_nonneg (hp j i)).star_eq
  have hn : v x ≠ 0 := fun he => hx (congrFun he w)
  exact column_minor (hs x) (hs y) hn (h.overlap hq hm hp w x y hx hy) r s

theorem row_minor (h : Labels k Γ n a p) (hq : NoQ k Γ) {M : Sq I}
    (hm : ClassicalTable k Γ n M) (hp : ∀ i j, 0 ≤ M i j)
    (x y w : I) (hx : M x w ≠ 0) (hy : M y w ≠ 0) (z : I) :
    M x w * M y z = M y w * M x z :=
  overlap_minor h hq hm.transpose (fun i j => hp j i) w x y hx hy w z

variable [Fintype D]

def gramTable (M : I → Sq D) : Sq I :=
  Matrix.of fun i j => ((M i)ᴴ * M i * ((M j)ᴴ * M j)).trace

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem gramTable_nonnegative (M : I → Sq D) (i j : I) : 0 ≤ gramTable M i j := by
  have hh := (posSemidef_conjTranspose_mul_self (M i * (M j)ᴴ)).trace_nonneg
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc (M j), trace_mul_cycle, trace_mul_comm ((M j)ᴴ * M j)] at hh
  exact hh

theorem gramTest_of_noQ (h : Labels k Γ n a p) (hq : NoQ k Γ) {M : I → Sq D}
    (hm : ClassicalTable k Γ n (gramTable M)) : GramTest M := by
  intro i j
  by_cases hij : gramTable M i j = 0
  · exact Or.inl hij
  right
  have hii : gramTable M i i ≠ 0 := by
    intro hz
    have he : (M i)ᴴ * M i = 0 := by
      apply trace_conjTranspose_mul_self_eq_zero_iff.mp
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      exact hz
    exact hij (by simp only [gramTable, of_apply, he, Matrix.zero_mul, trace_zero])
  have he := overlap_minor h hq hm (gramTable_nonnegative _) i i j hii hij i j
  have hs : gramTable M j i = gramTable M i j := trace_mul_comm _ _
  rw [hs, ← sq] at he
  exact he

end
end Holant.Measurement

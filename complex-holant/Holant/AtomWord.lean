import Holant.AtomTable

/-! # Vertex scalars for the fixed matrices -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}

variable (h : a.Stable n) {i : X} {t : Active y i}

def ratio (p : a.LocalEnd n t) : ℂ := (table_spec h p).2.choose

theorem ratio_ne (p : a.LocalEnd n t) : ratio h p ≠ 0 := (table_spec h p).2.choose_spec.1

theorem rescale (p : a.LocalEnd n t) : pair h p = ratio h p • matrixAt h p :=
  (table_spec h p).2.choose_spec.2

def scalar (t : Active y i) : ℂ := a.coefficient n t * ∏ p ∈ starts h t, ratio h p

theorem scalar_ne (t : Active y i) : scalar h t ≠ 0 :=
  mul_ne_zero (a.coefficient_ne n t) (Finset.prod_ne_zero_iff.mpr fun p _ => ratio_ne h p)

theorem word_formula (t : Active y i) (z : a.tuple n t) :
    a.components n t z = scalar h t *
      ∏ p : starts h t, matrixAt h p.val (z p.val) (z (mate h p.val)) := by
  rw [factor_word h t z,scalar,mul_assoc,← Finset.prod_attach (starts h t) (ratio h)]
  rw [show (starts h t).attach = Finset.univ by ext; simp,← Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_attach (starts h t) (fun p => pair h p (z p) (z (mate h p))),
    show (starts h t).attach = Finset.univ by ext; simp]
  exact Finset.prod_congr rfl fun p _ => by rw [rescale, Matrix.smul_apply,smul_eq_mul]

end Holant.Layout.Network.Analysis

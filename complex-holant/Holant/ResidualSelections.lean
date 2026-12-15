import Holant.ResidualCoordinates

/-!
# Transfer to an arbitrary subset of sites

The selection and replacement description is intrinsic in the given
tensor coordinates. A regrouping into a single selected index and a
remaining index identifies it with the matrix transfer on a marginal.
-/

namespace Holant.Residual
open Matrix Classical
open scoped Kronecker
noncomputable section

variable {A B C P Ω J : Type} [Fintype A] [Fintype P]

def Selects (f : Matrix A Ω ℂ) (read : Ω → P) (put : Ω → P → Ω) (X : Sq A) : Prop :=
  ∃ Y : Sq P, ∀ a z, (X * f) a z = ∑ u, Y (read z) u * f a (put z u)

def segmented (f : Matrix A Ω ℂ) (e : B × C → Ω) : Matrix (A × B) C ℂ :=
  of fun i j => f i.1 (e (i.2, j))

variable [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]

theorem selections_iff (f : Matrix A Ω ℂ) (read : Ω → P) (put : Ω → P → Ω)
    (e : B × C → Ω) (hs : Function.Surjective e) (g : P ≃ B)
    (hr : ∀ b c, g (read (e (b, c))) = b)
    (hw : ∀ b c u, put (e (b, c)) u = e (g u, c)) (X : Sq A) :
    Selects f read put X ↔ Transfers (segmented f e * (segmented f e)ᴴ) X := by
  rw [transfers_gram]
  constructor
  · rintro ⟨Y, hy⟩
    refine ⟨Y.submatrix g.symm g.symm, ?_⟩
    ext ⟨a, b⟩ c
    simp [mul_apply, Fintype.sum_prod_type, one_apply, segmented]
    refine (hy a (e (b, c))).trans (Fintype.sum_equiv g _ _ ?_)
    intro u
    rw [hw, show g.symm b = read (e (b, c)) from (congrArg g.symm (hr b c)).symm.trans (g.symm_apply_apply _), g.symm_apply_apply]
  · rintro ⟨Y, hy⟩
    refine ⟨Y.submatrix g g, fun a z => ?_⟩
    obtain ⟨⟨b, c⟩, rfl⟩ := hs z
    have hh := congrArg (fun M => M (a, b) c) hy
    simp [mul_apply, Fintype.sum_prod_type, one_apply, segmented] at hh
    refine hh.trans (Fintype.sum_equiv g.symm _ _ ?_)
    intro u
    simp only [submatrix_apply, hw, hr, g.apply_symm_apply]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem partial_segmented [Fintype Ω] (f : Matrix A Ω ℂ) (e : B × C ≃ Ω) :
    partialLeft (segmented f e * (segmented f e)ᴴ) = f * fᴴ := by
  ext i j
  simp only [partialLeft, segmented, of_apply, mul_apply, conjTranspose_apply,
    ← Fintype.sum_prod_type']
  exact e.sum_comp (fun z => f i z * star (f j z))

variable {V : J → Type} [DecidableEq J] [Fintype J] [∀ j, Fintype (V j)]

def Through (f : Matrix A (∀ j, V j) ℂ) (s : Finset J) (X : Sq A) :=
  Selects f (view s) (replacePart s) X

def ToSlot (f : Matrix A (∀ j, V j) ℂ) (i : J) (X : Sq A) :=
  Selects f (fun z => z i) (fun z => Function.update z i) X

variable {f : Matrix A (∀ j, V j) ℂ}

theorem Through.all (hu : IsUnit (f * fᴴ)) (X : Sq A) : Through f Finset.univ X := by
  let R := fᴴ * (f * fᴴ)⁻¹
  have he : f * R = 1 := by
    rw [show R = _ from rfl, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)]
  let Y := R * (X * f)
  have hy : X * f = f * Y := by rw [show Y = _ from rfl, ← Matrix.mul_assoc, he, Matrix.one_mul]
  let e := allCoordinates V
  refine ⟨Yᵀ.submatrix e.symm e.symm, fun a z => ?_⟩
  rw [hy, mul_apply]
  apply Fintype.sum_equiv e
  intro t
  change _ = Y (e.symm (e t)) (e.symm (e z)) * _
  rw [e.symm_apply_apply, e.symm_apply_apply, replace_all]
  change _ = Y t z * f a (e.symm (e t))
  rw [e.symm_apply_apply, mul_comm]

theorem Through.empty (hu : IsUnit (f * fᴴ)) (X : Sq A) :
    Through f ∅ X ↔ ∃ z : ℂ, X = z • 1 := by
  let u : Slice V ∅ := fun i => (Finset.notMem_empty _ i.property).elim
  have he (v : Slice V ∅) : v = u := by
    funext j
    exact (Finset.notMem_empty _ j.property).elim
  have hh (z : ∀ j, V j) : replacePart ∅ z u = z := by ext; simp [replacePart]
  constructor
  · rintro ⟨Y, hy⟩
    have hz : X * f = Y u u • f := by
      ext a z
      rw [hy, Fintype.sum_eq_single u, he (view ∅ z), hh, Matrix.smul_apply, smul_eq_mul]
      exact fun v hn => (hn (he v)).elim
    refine ⟨Y u u, hu.mul_left_inj.mp ?_⟩
    rw [← Matrix.mul_assoc, hz, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  · rintro ⟨c, rfl⟩
    refine ⟨of fun _ _ => c, fun a z => ?_⟩
    rw [Fintype.sum_eq_single u, hh, of_apply, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul]
    exact fun v hn => (hn (he v)).elim

end
end Holant.Residual

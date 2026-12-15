import Holant.MonomialTest
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Projection onto the permutations of like physical slots

The trace pairing is nondegenerate on the permutation span since every
permutation is real. The projection commutes with arbitrary permutations
of the output bundle, even when the new bundle has a different shape.
-/
open Matrix
open scoped ComplexOrder
noncomputable section
namespace Holant.Replica
open Classical

variable {A B C : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C}

def incidence (e : B ≃ A) : Matrix A B ℂ :=
  Matrix.of fun i j => if i = e j then 1 else 0

def Wiring (a : Bundle A) (b : Bundle B) :=
  Submodule.span ℂ {M : Matrix A B ℂ | ∃ e : B ≃ A, b.Perm a e ∧ M = incidence e}

theorem Wiring.perm {e : B ≃ A} (h : b.Perm a e) : incidence e ∈ Wiring a b :=
  Submodule.subset_span ⟨e,h,rfl⟩

theorem Wiring.one [DecidableEq A] (a : Bundle A) : (1 : Sq A) ∈ Wiring a a := by
  have he : (1 : Sq A) = incidence (Equiv.refl A) := by ext; simp [incidence,one_apply]; split <;> simp_all
  exact he.symm ▸ Wiring.perm (.refl a)

theorem Wiring.conjugate {M : Matrix A B ℂ} (h : M ∈ Wiring a b) : M.map star ∈ Wiring a b := by
  induction h using Submodule.span_induction with
  | mem M h =>
    obtain ⟨e,he,rfl⟩ := h
    have hh : (incidence e).map star = incidence e := by ext; simp [incidence]
    exact hh.symm ▸ Wiring.perm he
  | zero => simp
  | add X Y _ _ hx hy =>
    have hh : (X + Y).map star = X.map star + Y.map star := by ext; simp
    rw [hh]
    exact (Wiring a b).add_mem hx hy
  | smul z X _ hx =>
    have hh : (z • X).map star = star z • X.map star := by ext; simp
    rw [hh]
    exact (Wiring a b).smul_mem _ hx

def changeRows (e : A ≃ C) (X : Matrix A B ℂ) : Matrix C B ℂ := X.submatrix e.symm id

theorem Wiring.change {e : A ≃ C} (he : a.Perm c e) {M : Matrix A B ℂ}
    (h : M ∈ Wiring a b) : changeRows e M ∈ Wiring c b := by
  induction h using Submodule.span_induction with
  | mem M h =>
    obtain ⟨f,hf,rfl⟩ := h
    have hh : changeRows e (incidence f) = incidence (f.trans e) := by
      ext
      simp [changeRows,incidence,Equiv.symm_apply_eq]; split <;> simp_all
    rw [hh]
    exact Wiring.perm (hf.trans he)
  | zero => exact (Wiring c b).zero_mem
  | add _ _ _ _ hx hy => exact (Wiring c b).add_mem hx hy
  | smul z _ _ hx => exact (Wiring c b).smul_mem z hx

variable [Fintype A] [Fintype B] [Fintype C]
variable (a b) in
def testing : Matrix A B ℂ →ₗ[ℂ] Module.Dual ℂ (Wiring a b) where
  toFun X := {
    toFun Y := (Y.valᵀ * X).trace
    map_add' Y Z := by simp [Matrix.add_mul]
    map_smul' z Y := by simp [Matrix.smul_mul] }
  map_add' X Z := by ext Y; simp [Matrix.mul_add]
  map_smul' z X := by ext Y; simp [Matrix.mul_smul]

variable (a b) in
def tEquiv : Wiring a b ≃ₗ[ℂ] Module.Dual ℂ (Wiring a b) :=
  LinearEquiv.ofInjectiveOfFinrankEq ((testing a b).comp (Wiring a b).subtype) (by
    apply (injective_iff_map_eq_zero _).mpr
    intro X hx
    apply Subtype.ext
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    have h := DFunLike.congr_fun hx (⟨_,Wiring.conjugate X.property⟩ : Wiring a b)
    change ((X.val.map star)ᵀ * X.val).trace = 0 at h
    exact h)
    Subspace.dual_finrank_eq.symm

variable (a b) in
def project : Matrix A B ℂ →ₗ[ℂ] Matrix A B ℂ :=
  (Wiring a b).subtype.comp ((tEquiv a b).symm.toLinearMap.comp (testing a b))

theorem project_mem (a : Bundle A) (b : Bundle B) (X : Matrix A B ℂ) :
    project a b X ∈ Wiring a b := ((tEquiv a b).symm _).property

theorem project_pairs (a : Bundle A) (b : Bundle B) (X : Matrix A B ℂ)
    {Y : Matrix A B ℂ} (h : Y ∈ Wiring a b) :
    (Yᵀ * project a b X).trace = (Yᵀ * X).trace :=
  by
    let Z := (tEquiv a b).symm (testing a b X)
    have hz : tEquiv a b Z = testing a b X :=
      (tEquiv a b).apply_symm_apply _
    change testing a b Z.val = testing a b X at hz
    change (Yᵀ * Z.val).trace = _
    exact DFunLike.congr_fun hz (⟨Y,h⟩ : Wiring a b)

theorem project_unique {X Z : Matrix A B ℂ} (h : Z ∈ Wiring a b)
    (hh : ∀ Y ∈ Wiring a b, (Yᵀ * Z).trace = (Yᵀ * X).trace) :
    project a b X = Z := by
  have hz : (tEquiv a b).symm (testing a b X) = ⟨Z,h⟩ := by
    apply (tEquiv a b).injective
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.ext fun Y => (hh Y Y.property).symm
  exact congrArg Subtype.val hz

theorem project_rows {e : A ≃ C} (he : a.Perm c e) (b : Bundle B)
    (X : Matrix A B ℂ) :
    project c b (changeRows e X) = changeRows e (project a b X) := by
  apply project_unique (Wiring.change he (project_mem a b X))
  intro Y hy
  have hh (Z : Matrix A B ℂ) : Yᵀ * changeRows e Z = (changeRows e.symm Y)ᵀ * Z := by
    ext i j
    simp only [mul_apply,transpose_apply,changeRows,submatrix_apply,Equiv.symm_symm,id_eq]
    exact Fintype.sum_equiv e.symm _ _ fun k => by simp
  rw [hh,hh]
  exact project_pairs _ _ _ (Wiring.change he.symm hy)

end Holant.Replica

import Holant.CopyError

/-!
# Exact copy algebra in finite order

The input convention is fixed throughout. Only the space on which
the left multiplication matrices act needs an approximate eigenbasis.
The table of their diagonals gives the next basis. One last iteration
fixes its relation with the input indices.
-/

open Matrix
noncomputable section
namespace Holant.Jets
open Classical

variable {A R : Type} [Fintype A] [DecidableEq A] [CommRing R] [Algebra ℂ R] {e : R →ₐ[ℂ] ℂ}

theorem Residue.det (h : Residue e) {M : Matrix A A R} (hm : e.mapMatrix M = 1) :
    IsUnit M.det := by
  apply h.unit
  change e.toRingHom M.det ≠ 0
  rw [RingHom.map_det]
  change (e.mapMatrix M).det ≠ 0
  rw [hm,det_one]
  exact one_ne_zero

theorem inv_image {M : Matrix A A R} (hm : e.mapMatrix M = 1) (hu : IsUnit M.det) :
    e.mapMatrix M⁻¹ = 1 := by
  have he := congrArg e.mapMatrix (nonsing_inv_mul M hu)
  rwa [map_mul,hm,Matrix.mul_one,map_one] at he

namespace Multiplication
variable {L : Letters A R}

def step (L : Letters A R) : Letters A R := fun i => (gram L)⁻¹ * cube L i

def Close (e : R →ₐ[ℂ] ℂ) (L : Letters A R) := image e.toRingHom L = copy A ℂ

theorem Close.gram_one (h : Close e L) : e.mapMatrix (gram L) = 1 := by
  change e.toRingHom.mapMatrix (gram L) = _
  rw [gram_image,h,gram_copy]

theorem Close.diag_one (h : Close e L) : e.mapMatrix (diagTable L) = 1 := by
  change e.toRingHom.mapMatrix (diagTable L) = _
  rw [diag_image,h,diag_copy]

theorem Close.right (h : Close e L) (he : Residue e) (i : A) :
    gram L * step L i = cube L i :=
  mul_nonsing_inv_cancel_left _ _ (he.det h.gram_one)

theorem Close.next (h : Close e L) (he : Residue e) : Close e (step L) := by
  have hh : image e.toRingHom (cube L) = copy A ℂ := by rw [cube_image,h,cube_copy]
  funext i
  have hi := congrArg e.mapMatrix (h.right he i)
  rw [map_mul,h.gram_one,Matrix.one_mul] at hi
  exact hi.trans (congrFun hh i)

theorem Close.change (h : Close e L) {U V : Matrix A A R}
    (hu : e.mapMatrix U = 1) (hv : e.mapMatrix V = 1) : Close e (conj U V L) := by
  unfold Close
  rw [conj_image,show e.toRingHom.mapMatrix U = 1 from hu,
    show e.toRingHom.mapMatrix V = 1 from hv,h]
  funext i
  rw [conj,Matrix.one_mul,Matrix.mul_one]

theorem Close.off (h : Close e L) : Small (RingHom.ker e.toRingHom) L := by
  intro i a b hab
  rw [RingHom.mem_ker]
  exact (congrArg (fun T => T i a b) h).trans (diagonal_apply_ne _ hab)

structure Stage (e : R →ₐ[ℂ] ℂ) (L : Letters A R) (n : ℕ) where
  U : Matrix A A R
  V : Matrix A A R
  valid : U*V = 1
  first : e.mapMatrix U = 1
  second : e.mapMatrix V = 1
  near : Close e L
  off : Small (RingHom.ker e.toRingHom ^ (n+1)) (conj U V L)

def Stage.start (h : Close e L) : Stage e L 0 where
  U := 1
  V := 1
  valid := Matrix.one_mul _
  first := map_one _
  second := map_one _
  near := h
  off := by
    rw [Nat.zero_add,pow_one]
    exact (h.change (map_one _) (map_one _)).off

def Stage.advance {n : ℕ} (h : Stage e L n) (he : Residue e) : Stage e (step L) (n+1) := by
  let G := conj h.U h.V L
  let H := diagTable G
  have hv : e.mapMatrix H = 1 := (h.near.change h.first h.second).diag_one
  have ht := he.det hv
  refine ⟨H⁻¹,H,nonsing_inv_mul H ht,inv_image hv ht,hv,h.near.next he,?_⟩
  intro i a b hab
  have hm : gram G * step L i = cube G i := by
    rw [show G = _ from rfl,gram_conj h.valid,cube_conj h.valid,h.near.right he]
  have hs := improve h.off i hm (mul_nonsing_inv H ht) a b
  rw [Matrix.sub_apply,column,diagonal_apply_ne _ hab,sub_zero,← pow_mul] at hs
  exact Ideal.pow_le_pow_right (show n+1+1 ≤ (n+1)*2 by omega) hs

theorem exact_copy (h : Close e L) (he : Residue e) :
    ∃ (n : ℕ) (U V : Matrix A A R), U*V = 1 ∧ V*U = 1 ∧ e.mapMatrix U = 1 ∧
      e.mapMatrix V = 1 ∧ ∀ i, (step^[n] L) i = U * column V i * V := by
  have go (n : ℕ) : Nonempty (Stage e (step^[n] L) n) := by
    induction n with
    | zero => exact ⟨Stage.start h⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.map fun g => g.advance he
  obtain ⟨d,hd,hz⟩ := he
  obtain ⟨g⟩ := go d
  let G := conj g.U g.V (step^[d] L)
  let H := diagTable G
  have hv : e.mapMatrix H = 1 := (g.near.change g.first g.second).diag_one
  have ht := Residue.det ⟨d,hd,hz⟩ hv
  refine ⟨d+1,H⁻¹,H,nonsing_inv_mul H ht,mul_nonsing_inv H ht,inv_image hv ht,hv,?_⟩
  intro i
  rw [Function.iterate_succ_apply']
  have hc : CrossZero G := by
    intro u v a b c l hab _
    have hs := g.off u a b hab
    rw [pow_succ,hz,Ideal.bot_mul,Ideal.mem_bot] at hs
    exact mul_eq_zero_of_left hs _
  have hm : gram G * step (step^[d] L) i = cube G i := by
    rw [show G = _ from rfl,gram_conj g.valid,cube_conj g.valid,g.near.right ⟨d,hd,hz⟩]
  have hh : H * step (step^[d] L) i * H⁻¹ = column H i :=
    hc.improve i hm (mul_nonsing_inv H ht)
  rw [← hh,← Matrix.mul_assoc,← Matrix.mul_assoc,nonsing_inv_mul _ ht,Matrix.one_mul,
    Matrix.mul_assoc,nonsing_inv_mul _ ht,Matrix.mul_one]

end Multiplication
end Holant.Jets

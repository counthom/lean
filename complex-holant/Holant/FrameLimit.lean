import Holant.RegularMap
import Holant.CyclicCurve

/-!
# Lifting a specified frame of an idempotent

The comparison map of two idempotents is the identity when they agree.
On its determinant open set we transport the specified frame. There is
no need to choose minors or stratify by rank.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant

variable {U : Type*} {A B D I : Type} {c : U → I → ℂ}

def PolyMatrix (c : U → I → ℂ) (F : U → Matrix A B ℂ) :=
  ∀ i j, PolyFn c (fun u => F u i j)

namespace PolyMatrix

theorem const (c : U → I → ℂ) (M : Matrix A B ℂ) : PolyMatrix c (fun _ => M) :=
  fun _ _ => .const _ _

variable {F H : U → Matrix A B ℂ} {G : U → Matrix B D ℂ}

theorem mul [Fintype B] (h : PolyMatrix c F) (g : PolyMatrix c G) :
    PolyMatrix c (fun t => F t * G t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact PolyFn.sum fun k => (h i k).mul (g k j)

theorem sub (h : PolyMatrix c F) (g : PolyMatrix c H) :
    PolyMatrix c (fun t => F t - H t) := fun i j => (h i j).sub (g i j)

theorem add (h : PolyMatrix c F) (g : PolyMatrix c H) :
    PolyMatrix c (fun t => F t + H t) := fun i j => (h i j).add (g i j)

theorem transpose (h : PolyMatrix c F) : PolyMatrix c (fun t => (F t)ᵀ) :=
  fun i j => h j i

theorem kron {C E : Type} {L : U → Matrix C E ℂ} (h : PolyMatrix c F) (g : PolyMatrix c L) :
    PolyMatrix c (fun t => F t ⊗ₖ L t) :=
  fun i j => (h i.1 j.1).mul (g i.2 j.2)

theorem equal {x : U} {S : Set U} (h : PolyMatrix c F) (g : PolyMatrix c H)
    (hx : x ∈ zClosure c S) (hs : ∀ t ∈ S, F t = H t) : F x = H x := by
  ext i j
  exact (h i j).equal (g i j) hx fun t ht => congrArg (fun M => M i j) (hs t ht)

end PolyMatrix

namespace Jets

abbrev Framed (A B : Type) (U : Type*) := U × Matrix A B ℂ × Matrix B A ℂ

def readFrame (c : U → I → ℂ) (y : Framed A B U) : I ⊕ (A × B) ⊕ (B × A) → ℂ :=
  Sum.elim (c y.1) (Sum.elim (fun t => y.2.1 t.1 t.2) (fun t => y.2.2 t.1 t.2))

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem frame_limit {S : Set U} {x : U} {P : U → Sq A}
    (h : PolyMatrix c P) (hx : x ∈ zClosure c S) (hs : ∀ y ∈ S, IsIdempotentElem (P y))
    {J : Matrix A B ℂ} {L : Matrix B A ℂ} (he : L * J = 1) (hp : P x = J * L) :
    (x,J,L) ∈ zClosure (readFrame c) {y : Framed A B U |
      y.1 ∈ S ∧ y.2.2 * y.2.1 = 1 ∧ P y.1 = y.2.1 * y.2.2} := by
  let G (t : U) := P t * P x + (1 - P t)*(1 - P x)
  have hg : PolyMatrix c G :=
    (h.mul (.const _ _)).add (((PolyMatrix.const c _).sub h).mul (.const _ _))
  have hi : P x * P x = P x := by rw [hp,Matrix.mul_assoc,← Matrix.mul_assoc L,he,Matrix.one_mul]
  have hid : G x = 1 := by
    unfold G
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero,
      add_sub_cancel]
  let F (t : U) : Framed A B U := (t,G t * J,L * (G t)⁻¹)
  have hF : F x = (x,J,L) := by simp [F,hid]
  rw [← hF]
  have hu : IsUnit (G x) := hid.symm ▸ isUnit_one
  refine FractionAt.map (F := F) ?_ ((PolyFn.det hg).on_open hx
    ((G x).isUnit_iff_isUnit_det.mp hu).ne_zero) ?_
  · rintro (i|⟨i,j⟩|⟨i,j⟩)
    · exact (PolyFn.var c i).fraction _
    · exact ((hg.mul (.const _ J)) i j).fraction _
    change FractionAt c x (fun y => (L * (G y)⁻¹) i j)
    simp only [Matrix.mul_apply]
    exact FractionAt.sum fun k =>
      ((PolyFn.const c (L i k)).fraction x).mul (FractionAt.inverse hg hu k j)
  intro t ht
  have hn := isUnit_iff_ne_zero.mpr ht.2
  have htg : P t * G t = G t * P x := by
    have htt : P t * P t = P t := hs t ht.1
    have hl : P t * (1 - P t) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,htt,sub_self]
    have hr : (1 - P x) * P x = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hi,sub_self]
    unfold G
    rw [Matrix.mul_add,← Matrix.mul_assoc,htt,← Matrix.mul_assoc,hl,
      Matrix.zero_mul,add_zero,Matrix.add_mul,Matrix.mul_assoc,hi,Matrix.mul_assoc,
      hr,Matrix.mul_zero,add_zero]
  apply mem_zClosure
  refine ⟨ht.1,?_,?_⟩
  · change L * (G t)⁻¹ * (G t * J) = 1
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (G t)⁻¹,Matrix.nonsing_inv_mul _ hn,
      Matrix.one_mul,he]
  change P t = G t * J * (L * (G t)⁻¹)
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (G t) J,← hp,← htg,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hn,Matrix.mul_one]

end Jets
end Holant

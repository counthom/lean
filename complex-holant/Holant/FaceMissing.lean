import Holant.FaceAxis

/-! # A missing slot direction annihilates each open product -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Strand Frozen
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {x y : Data R N} {t : Choice N} {c : Closed R N}
variable {d : Profile R} {z : TableAt t}


theorem kill_tensor {A : Type} [Fintype A] [DecidableEq A] {V : A → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (v : ∀ i, V i → ℂ)
    {i : A} (L : Sq (V i)) (m : L *ᵥ v i = 0) :
    Residual.axis i L *ᵥ OpenProduct.tensor v = 0 := by
  rw [axis_tensor,OpenProduct.act]
  funext u
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp only [Function.update_self,m,Pi.zero_apply])

theorem kill_joint {A : Type} [Fintype A] [DecidableEq A] {J : A → Type}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {V : ∀ i, J i → Type}
    [∀ i j, Fintype (V i j)] [∀ i j, DecidableEq (V i j)] (v : ∀ i, block V i → ℂ)
    {i : A} {j : J i} (L : Sq (V i j)) (m : Residual.axis j L *ᵥ v i = 0) :
    Residual.axis ⟨i,j⟩ L *ᵥ OpenProduct.joint v = 0 := by
  have e := group_axis (V := V) i j L (OpenProduct.joint v)
  have f : OpenProduct.joint v ∘ (collect V).symm = OpenProduct.tensor v := rfl
  rw [f,kill_tensor v _ m] at e
  funext u
  exact (congrFun e (collect V u)).symm

def Missing (x : Data R N) (p : Incidence R N) (s : (edgeAt N p.1 p.2).I)
    (L : Sq ((edgeAt N p.1 p.2).V s)) :=
  ∀ r, L * (words x p.1).rows p.2 s r = 0

theorem Missing.local {p : Incidence R N} {s : (edgeAt N p.1 p.2).I}
    {L : Sq ((edgeAt N p.1 p.2).V s)} (m : Missing x p s L)
    (e : s = atPort t p) :
    Residual.axis p.2 (L.submatrix (recast (R := R) (e := (address R N p).1) e).symm
      (recast (R := R) (e := (address R N p).1) e).symm) *ᵥ row R N x p.1 (t p.1) = 0 := by
  subst s
  change Residual.axis p.2 L *ᵥ row R N x p.1 (t p.1) = 0
  by_cases n : row R N x p.1 (t p.1) ≠ 0
  · exact (kill_iff _ _ _).mp (m ⟨⟨t p.1,n⟩,rfl⟩)
  rw [not_ne_iff.mp n,mulVec_zero]

variable [DecidableEq E]

theorem Missing.sample_zero (h : Fits t d) (p : Incidence R N)
    (L : Sq (Space d (c.equiv p))) (m : Missing x p (d (c.equiv p)) L) :
    Residual.axis (c.equiv p) L *ᵥ sample c h x = 0 := by
  rw [sample,read,axis_place,merge_row]
  have v := kill_joint (V := fun i => letter R N i (t i)) (fun i => row R N x i (t i))
    (i := p.1) (j := p.2) _ (m.local (h p))
  erw [v]
  rfl

end Holant.Layout.Network.Faces

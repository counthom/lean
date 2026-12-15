import Holant.ReturnProduct
import Holant.PathReindex

/-!
# Collective support gives the identity in the return span

At a balanced catalogue each adjoint belongs to the linear diagram
space. Splicing it to the original row gives its Gram matrix. This
argument never assumes a free adjoint operation.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

variable {i : X} {j : (N i).I} {s : (edgeAt N i j).I} {M L : Sq ((edgeAt N i j).V s)}

theorem Minimum.catalogue (h : Minimum k k' Γ R N x y) :
    BalancedList (Network.catalogue y) := by
  obtain ⟨_,u⟩ := h.transport
  apply balanced_iff.mpr
  intro B
  rw [Network.catalogue,named,total_listed]
  exact u.separate B

theorem close_span (t : (N i).label.ι)
    {z : (tailPack (word R N i t) j).ι × letter R N i t j → ℂ}
    (h : z ∈ Replica.Space ⊤ (catalogue x)
      ((tailPack (word R N i t) j).slots.dual ⊙ₕ (word R N i t j).dual)) :
    (piece R N i t).row j (x ⟨i,t⟩) * (of fun r a => z (r,a)) ∈
      returnSpan x i j ((N i).sector t j) := by
  induction h using Submodule.span_induction with
  | mem u hu => exact Submodule.subset_span (ReturnAt.cut t (of fun r a => u (r,a)) hu)
  | zero =>
    change _ * (0 : Matrix _ _ ℂ) ∈ _
    rw [Matrix.mul_zero]
    exact Submodule.zero_mem _
  | add v w _ _ f g =>
    change _ * (of (fun r a => v (r,a)) + of (fun r a => w (r,a))) ∈ _
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ f g
  | smul z v _ f =>
    change _ * (z • of (fun r a => v (r,a))) ∈ _
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ z f

theorem gram_mem (h : BalancedList (catalogue x)) (t : (words x i).At j s) :
    (words x i).rows j s t * ((words x i).rows j s t)ᴴ ∈ returnSpan x i j s := by
  obtain ⟨t,rfl⟩ := t
  have he := h.reverse (row_draw x i t.val j)
  rw [Bundle.dual_pair] at he
  have g := close_span (i := i) (j := j) t.val (Replica.Space.perm (.comm _ _) he)
  let a := (piece R N i t.val).row j (x ⟨i,t.val⟩)
  change a * aᴴ ∈ _ at g
  have e := Path.gram_reindex (rowAt (row R N x i t.val) j) (tailPack (word R N i t.val) j).place.symm
  exact e ▸ g

theorem returns_of_support (h : BalancedList (catalogue x))
    (u : IsUnit (∑ t, (words x i).rows j s t * ((words x i).rows j s t)ᴴ)) :
    Returns x i j s :=
  Returns.of_unit (Submodule.sum_mem _ (fun t _ => gram_mem h t)) u

end Holant.Layout.Network

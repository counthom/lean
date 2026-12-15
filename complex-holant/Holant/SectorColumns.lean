import Holant.ColumnProduct

/-!
# The unnormalized basis of sector projections

Giving each word a separate coordinate makes the projections pairwise
orthogonal even when the sectors differ from one word to the next.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical Jets

variable {A B C Z : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C} {z : Bundle Z}
  {Γ : Menu} {k : Subfield ℂ} [Fintype Z] [DecidableEq Z]

theorem Slices.copyOut {v : Z → B × C → ℂ} (h : Slices k Γ z (b ⊙ₕ c) v)
    (e : CopyCone k Γ z) (s : Bool) :
    InCone k Γ ((z ⊙ₕ b) ⊙ₕ (z.side s ⊙ₕ c))
      (fun p => if p.1.1 = p.2.1 then v p.1.1 (p.1.2,p.2.2) else 0) := by
  have g : InCone k Γ ((z ⊙ₕ z.side s) ⊙ₕ z.dual)
      (fun p => trip (p.1.1,p.1.2,p.2)) :=
    ((e true s false).perm (.symm (.assoc _ _ _))).same (fun _ => rfl)
  apply InCone.same (g.join h).interchange
  intro p
  by_cases he : p.1.1 = p.2.1 <;> simp [trip,he]

namespace SectorColumns

variable {I : Z → Type} (P : ∀ t, I t → Sq A)

omit [Fintype Z] in
def J : Matrix (Library Z A) (Σ t, I t) ℂ :=
  of fun r i => if r.1 = i.1 then P i.1 i.2 r.2.1 r.2.2 else 0

omit [Fintype Z] in
theorem item_eq (t : Z) (i : Σ t, I t) :
    item (J P) t i = if t = i.1 then P i.1 i.2 else 0 := by
  ext
  by_cases h : t = i.1 <;> simp [item,J,h]

variable [Fintype A] [∀ t, DecidableEq (I t)]
  (h : ∀ t, Pieces (P t))

include h in
omit [Fintype Z] in
theorem product (t : Z) (i j : Σ t, I t) :
    item (J P) t i * item (J P) t j = if i = j then item (J P) t i else 0 := by
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,item_eq]
    split
    · exact ((h i.1).proj i.2).idem
    · exact Matrix.zero_mul _
  rw [ite_eq_right e,item_eq,item_eq]
  rcases i with ⟨u,i⟩
  rcases j with ⟨v,j⟩
  dsimp only
  split_ifs with g f
  · subst u; subst v
    exact (h t).off i j fun w => e (by rw [w])
  · rw [Matrix.mul_zero]
  · rw [Matrix.zero_mul]
  · rw [Matrix.zero_mul]

variable [∀ t, Fintype (I t)]

include h in
omit [Fintype Z] [∀ t, DecidableEq (I t)] [∀ t, Fintype (I t)] in
theorem hermitian (t : Z) (i : Σ t, I t) : (item (J P) t i).IsHermitian := by
  rw [item_eq]
  split
  · exact ((h i.1).proj i.2).herm
  · exact isHermitian_zero

include h in
theorem unit : IsUnit ((J P)ᴴ * J P) := by
  let d := fun i : Σ t, I t => (P i.1 i.2).trace
  have g : (J P)ᴴ * J P = diagonal d := by
    ext i j
    rw [mul_apply,Fintype.sum_prod_type,diagonal_apply]
    change (∑ t, star (flat (item (J P) t i)) ⬝ᵥ flat (item (J P) t j)) = _
    simp only [flat_inner,fun t => (hermitian P h t i).eq,product P h]
    by_cases w : i = j
    · subst j
      simp [item_eq,apply_ite trace,d]
    · simp [w]
  rw [g,isUnit_diagonal,Pi.isUnit_iff]
  exact fun i => isUnit_iff_ne_zero.mpr (((h i.1).proj i.2).tr_ne ((h i.1).ne i.2))

omit [Fintype A] [∀ t, DecidableEq (I t)] in
theorem cup (x y : Library Z A) :
    (J P * (J P)ᵀ) x y =
      if x.1 = y.1 then agreement (P x.1) (x.2.1,y.2.1) (x.2.2,y.2.2) else 0 := by
  rw [mul_apply,Fintype.sum_sigma,Fintype.sum_eq_single x.1]
  · by_cases g : x.1 = y.1 <;>
      simp [agreement,Matrix.sum_apply,kroneckerMap_apply,J,g,Ne.symm]
  · intro t ht
    simp [J,Ne.symm ht]

end SectorColumns
end Holant.Replica

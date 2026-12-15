import Holant.TiedDrawing
import Holant.ReturnProduct

/-! # A closing diagram as a tensor on the dual of the entire boundary -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica Residual
variable {I K : Type} [Fintype I] [DecidableEq I] {U : I → Type} {u : ∀ i, Bundle (U i)}
    {Γ Δ : Menu} (p : Packing u) (i : I)

def separate : (∀ j, U j) ≃ U i × (tailPack u i).ι where
  toFun z := (z i,(tailPack u i).place (fun j => z j.val))
  invFun x := putSite i x.1 ((tailPack u i).place.symm x.2)
  left_inv z := by dsimp only; rw [Equiv.symm_apply_apply,putSite_all]
  right_inv := by
    rintro ⟨a,z⟩
    refine Prod.ext (by simp [putSite]) ?_
    apply (tailPack u i).place.symm.injective
    simp only [Equiv.symm_apply_apply]
    funext j
    simp [putSite,j.property]

def expose := p.place.symm.trans (separate (u := u) i)

theorem legal : p.slots.Perm (u i ⊙ₕ (tailPack u i).slots) (expose p i) := by
  let q := tailPack u i
  have g : Layout.marks p.slots p.place =
      Layout.marks (u i ⊙ₕ q.slots) (separate (u := u) i) := by
    refine (p.law id).trans ?_
    rw [sum_others _ i,Layout.marks]
    exact congrArg (_ + ·) (q.law (fun (x : ∀ j, U j) l => x l.val)).symm
  obtain ⟨e,he,h⟩ := match_marks g
  have u' : e = expose p i := by
    ext1 x
    obtain ⟨z,rfl⟩ := p.place.surjective x
    rw [expose,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact h _
  exact u' ▸ he

def closing (y : p.ι → ℂ) : Matrix (tailPack u i).ι (U i) ℂ :=
  of fun r t => y ((expose p i).symm (t,r))

theorem close_draw {y : p.ι → ℂ} (h : Draw ⊤ Γ p.slots.dual y) :
    HasMap ⊤ Γ (tailPack u i).slots.dual (u i) (closing p i y) := by
  have l := Draw.perm (dual_perm (legal p i)) h
  exact Draw.perm (.comm _ _) l

theorem open_draw {M : Matrix (tailPack u i).ι (U i) ℂ}
    (h : HasMap ⊤ Γ (tailPack u i).slots.dual (u i) M) :
    ∃ y, Draw ⊤ Γ p.slots.dual y ∧ closing p i y = M := by
  have d := Draw.perm (dual_perm (legal p i)).symm (Draw.perm (.comm _ _) h)
  refine ⟨_,d,?_⟩
  ext r t
  change M ((expose p i) ((expose p i).symm (t,r))).2
    ((expose p i) ((expose p i).symm (t,r))).1 = _
  rw [Equiv.apply_symm_apply]

end Holant.Layout.Tied

import Holant.ResidualGluing
import Holant.IndexedReplay
import Holant.GraphPairing

/-!
# A cut return anchored at a specified occurrence of a vertex

The remaining ports are contracted by a single diagram of the list of
separate words. A straight through-wire without the specified vertex
does not give such a return.
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {I : Type} [Fintype I] [DecidableEq I] {U : I → Type} {u : ∀ i, Bundle (U i)}
  {Γ : Menu} {k : Subfield ℂ} (p : Packing u) (i : I)

abbrev tailPack (u : ∀ i, Bundle (U i)) (i : I) := Packing.choose (fun j : Neighbour i => u j.val)

def Packing.row (v : p.ι → ℂ) : Matrix (U i) (tailPack u i).ι ℂ :=
  (rowAt (v ∘ p.place) i).submatrix id (tailPack u i).place.symm

theorem Packing.row_replay {F : Values Γ → p.ι → ℂ} (h : Replay k Γ p.slots F) :
    Replay k Γ (u i ⊙ₕ (tailPack u i).slots) (fun w z => p.row i (F w) z.1 z.2) := by
  let q := tailPack u i
  let f (x : ∀ j, U j) := (x i,q.place (fun j => x j.val))
  have g : Layout.marks p.slots p.place = Layout.marks (u i ⊙ₕ q.slots) f := by
    refine (p.law id).trans ?_
    rw [sum_others _ i,Layout.marks]
    exact congrArg (_ + ·) (q.law (fun (x : ∀ j, U j) l => x l.val)).symm
  obtain ⟨e,he,hu⟩ := match_marks g
  convert h.perm he using 1
  funext w y
  obtain ⟨x,rfl⟩ := (p.place.trans e).surjective y
  rw [Equiv.trans_apply,Equiv.symm_apply_apply,hu]
  simp only [f,q,row,rowAt,submatrix_apply,of_apply,Equiv.symm_apply_apply,
    Function.comp_apply,id_eq,putSite_all]

theorem Packing.returning [Fintype (U i)] {F : Values Γ → p.ι → ℂ} (h : Replay k Γ p.slots F)
    {M : Matrix (tailPack u i).ι (U i) ℂ}
    (m : HasMap k Γ (tailPack u i).slots.dual (u i) M) (v : Values Γ) :
    ∃ N, HasMap k (changed Γ v) (tailPack u i).slots.dual (u i) N ∧
      Carries Γ v (u i) (p.row i (F (initial Γ)) * M) (p.row i (F v) * N) := by
  obtain ⟨G,hG,e⟩ := source_replay m
  let N := fun w => of fun r t => G w (r,t)
  have he : N (initial Γ) = M := by ext r t; exact congrFun e (r,t)
  have a := p.row_replay i h
  have b : Replay k Γ (u i ⊙ₕ (tailPack u i).slots.dual.dual)
      (fun w z => p.row i (F w) z.1 z.2) := by rwa [Bundle.dual_dual]
  refine ⟨N v,hG.draw v,?_⟩
  rw [← he]
  exact (b.join hG).carries v

theorem supported_of_separation {A X : Type} [Fintype A] [DecidableEq A] [Fintype X]
    {B : X → Type} [∀ i, Fintype (B i)] (F : ∀ i, Matrix A (B i) ℂ)
    (h : ∀ L : Sq A, (∀ i, L * F i = 0) → L = 0) :
    IsUnit (∑ i, F i * (F i)ᴴ) := by
  let G : Matrix A (Σ i, B i) ℂ := of fun r t => F t.1 r t.2
  have he : G * Gᴴ = ∑ i, F i * (F i)ᴴ := by
    ext r s
    simp [G,mul_apply,Matrix.sum_apply,Fintype.sum_sigma]
  rw [← he,row_full_iff]
  intro L R hl
  apply sub_eq_zero.mp
  apply h
  intro i
  rw [Matrix.sub_mul,sub_eq_zero]
  ext r s
  exact congrArg (fun M => M r ⟨i,s⟩) hl

end Holant.Layout

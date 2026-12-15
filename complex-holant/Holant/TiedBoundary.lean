import Holant.TiedShape

/-! # Lifting a cut with arbitrary grouped slots away from it -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica Residual
variable {I K T : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T]
    {U : I → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    {V : T → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    {u : ∀ i, Bundle (U i)} {v : ∀ z, Bundle (V z)}
    {r : Scheme K} {Γ Δ : Menu}
variable (p : Packing u) (q : Packing v) (d : Shape r u v)

def packGrid (d : Shape r u v) : Pack r p.slots where
  ι := q.ι
  slots := q.slots
  place := (Equiv.arrowCongr (Equiv.refl K) p.place.symm).trans
    ((arrange K U).trans (d.grid.trans q.place))
  law := by
    intro X f
    let m (x : X) (k : K) := p.place.symm (f x k)
    refine (q.law (fun x => d.grid (arrange K U (m x)))).trans ?_
    rw [d.law]
    have e := p.law (fun z : X × K => m z.1 z.2)
    simp only [m,Equiv.apply_symm_apply] at e
    rw [e]
    rfl

omit [DecidableEq K] [DecidableEq I] [DecidableEq T] [∀ j, Fintype (U j)]
    [∀ j, DecidableEq (U j)] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] in
theorem parallel_grid (x : p.ι → ℂ) {y : q.ι → ℂ} (h : Draw ⊤ Δ q.slots y)
    (l : y ∘ q.place = d.lift (x ∘ p.place)) : Parallel r Δ p.slots x := by
  apply parallel_of (packGrid p q d) (f := y) h
  intro z
  let f := fun k => p.place.symm (z k)
  refine (congrFun l (d.grid (arrange K U f))).trans ?_
  simp only [Shape.lift,repeatOn,Equiv.symm_apply_apply,Function.comp_apply,f,
    Equiv.apply_symm_apply]

omit [DecidableEq K] [DecidableEq I] [DecidableEq T] [∀ j, Fintype (U j)]
    [∀ j, DecidableEq (U j)] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] in
theorem close_grid {y : p.ι → ℂ} (l : Parallel r Δ p.slots.dual y) :
    ∃ z, Draw ⊤ Δ q.slots.dual z ∧ z ∘ q.place = d.lift (y ∘ p.place) := by
  refine ⟨_,l (dual (packGrid p q d)),?_⟩
  funext w
  change (∏ k, y (p.place ((arrange K U).symm (d.grid.symm (q.place.symm (q.place w))) k))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem replicate_cut (x : p.ι → ℂ) {z : q.ι → ℂ} {i : I} {k : K} {j : T}
    {e : U i ≃ V j} (s : d.single k i j e)
    (l : z ∘ q.place = d.lift (x ∘ p.place)) (f : Names r Γ Δ)
    {M : Matrix (tailPack u i).ι (U i) ℂ}
    (m : HasMap ⊤ Γ (tailPack u i).slots.dual (u i) M) :
    ∃ P, HasMap ⊤ Δ (tailPack v j).slots.dual (v j) P ∧
      q.row j z * P =
        (p.row i x * M).trace ^ Fintype.card (Neighbour k) •
          (p.row i x * M).submatrix e.symm e.symm := by
  obtain ⟨y,h,rfl⟩ := open_draw p i m
  obtain ⟨w,b,g⟩ := close_grid p q d (f.draw h)
  refine ⟨_,close_draw q j b,?_⟩
  rw [← kernel_eq,← kernel_eq,l,g,d.kernel_lift _ _ s]

end Holant.Layout.Tied

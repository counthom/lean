import Holant.PackedCuts
import Holant.TraceFaces
import Holant.TraceImages

/-!
# A covering family of tensor rows

At this stage only one full word is required per sector. Other words
are arbitrary, and the dimensions of the spectator frames can depend
on the selected word.
-/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {I A Z S : Type} [Fintype I] [DecidableEq I] {U W : I → Type}
  {w : ∀ i, Bundle (W i)} {a : Bundle A} {z : Bundle Z} {k : Subfield ℂ} {Γ : Menu}
  [Fintype A] [Fintype Z] [∀ i, Fintype (W i)]
  {V : S → Type} [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)]
  {E : ∀ s, Matrix A (V s) ℂ} {f : Z → Matrix A (∀ i, W i) ℂ}

structure Full (k : Subfield ℂ) (Γ : Menu) (z : Bundle Z) (a : Bundle A)
    (w : ∀ i, Bundle (W i)) (E : ∀ s, Matrix A (V s) ℂ)
    (f : Z → Matrix A (∀ i, W i) ℂ) : Prop where
  rows : Rows k Γ z a w f
  labels : Alphabet k Γ z
  site : SlotControl k Γ a E
  cover : ∀ r, ∃ (t : Z) (U : I → Type) (_ : ∀ i, Fintype (U i))
      (L : ∀ i, Matrix (W i) (U i) ℂ) (v : Matrix (V r) (∀ i, U i) ℂ),
    (∀ i, Frame (L i)) ∧ f t = E r * v * (across L)ᵀ ∧ IsUnit (v*vᴴ)

namespace Full
variable (h : Full k Γ z a w E f) {i : I} {s : Finset I} (hi : i ∉ s)
  (p : Packing (fun j : s => w j.val))
  (q : Packing (fun j : {l // l ∉ insert i s} => w j.val))

include h

theorem pair :
    PairFamily k Γ z a (w i ⊙ₕ p.slots) E (fun t => state hi p q (f t)) := by
  refine ⟨h.labels,h.rows.state_cone hi p q h.site.stable (copies_of_alphabet h.labels),
    fun _ => posSemidef_self_mul_conjTranspose _,?_⟩
  intro r
  obtain ⟨t,U,u,L,v,hL,hf,hv⟩ := h.cover r
  refine ⟨t,U i × Slice U s,inferInstance,L i ⊗ₖ (part L s).submatrix p.place.symm id,
    grouped v hi,(hL i).kron (sub_frame p L hL),?_,by rwa [grouped_partial]⟩
  rw [hf,state_eq hi p q (E r) L v hL]

theorem left :
    PairFamily k Γ z a (w i) E (fun t => dropRight (state hi p q (f t))) := by
  refine ⟨h.labels,(h.pair hi p q).cone.right,fun t => ?_,?_⟩
  · rw [state,dropRight_gram]
    exact posSemidef_self_mul_conjTranspose _
  intro r
  obtain ⟨t,U,u,L,v,hL,hf,hv⟩ := h.cover r
  refine ⟨t,U i,inferInstance,L i,dropRight (grouped v hi),hL i,?_,
    by rwa [partial_dropRight,grouped_partial]⟩
  rw [hf,state_eq hi p q (E r) L v hL,right_image _ _ (sub_frame p L hL)]

theorem rest :
    PairFamily k Γ z a p.slots E (fun t => dropMiddle (state hi p q (f t))) := by
  refine ⟨h.labels,(h.pair hi p q).cone.middle,fun t => ?_,?_⟩
  · rw [state,dropMiddle_gram]
    exact posSemidef_self_mul_conjTranspose _
  intro r
  obtain ⟨t,U,u,L,v,hL,hf,hv⟩ := h.cover r
  refine ⟨t,Slice U s,inferInstance,(part L s).submatrix p.place.symm id,
    dropMiddle (grouped v hi),sub_frame p L hL,?_,by rwa [partial_dropMiddle,grouped_partial]⟩
  rw [hf,state_eq hi p q (E r) L v hL,middle_image _ (hL i)]

end Full
end Holant.Layout

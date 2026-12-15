import Holant.RowsFull

/-! # All partitions of one fixed word, including empty groups -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout.Full
open Classical Replica Residual

variable {I A Z S : Type} [Fintype I] [DecidableEq I] {U W : I → Type}
  {w : ∀ i, Bundle (W i)} {a : Bundle A} {z : Bundle Z} {k : Subfield ℂ} {Γ : Menu}
  [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z] [∀ i, Fintype (W i)]
  [∀ i, Fintype (U i)] {V : S → Type}
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)] [∀ r, Nonempty (V r)]
  {E : ∀ r, Matrix A (V r) ℂ} {f : Z → Matrix A (∀ i, W i) ℂ}
  (h : Full k Γ z a w E f) {r : S} {t : Z}
  {v : Matrix (V r) (∀ i, U i) ℂ} {L : ∀ i, Matrix (W i) (U i) ℂ}

include h

theorem partition (l : ∀ i, Frame (L i)) (e : f t = E r * v * (across L)ᵀ)
    (u : IsUnit (v*vᴴ)) {i : I} {s : Finset I} (hi : i ∉ s) :
    OrdinaryTest (grouped v hi) ∧ OrdinaryTest (dropRight (grouped v hi)) ∧
    OrdinaryTest (dropMiddle (grouped v hi)) ∧ DoubledTest (grouped v hi) := by
  let p := Packing.choose (fun j : s => w j.val)
  let q := Packing.choose (fun j : {m // m ∉ insert i s} => w j.val)
  have he := (congrArg (state hi p q) e).trans (state_eq hi p q (E r) L v l)
  have hp := sub_frame p L l
  have hh : IsUnit (partialLeft (grouped v hi)) := by rwa [grouped_partial]
  have hu := (congrArg dropRight he).trans (right_image _ _ hp _)
  have hv := (congrArg dropMiddle he).trans (middle_image _ (l i) _ _)
  exact ⟨((h.pair hi p q).single h.site ((l i).kron hp) he hh).ordinary,
    ((h.left hi p q).single h.site (l i) hu (by rwa [partial_dropRight])).ordinary,
    ((h.rest hi p q).single h.site hp hv (by rwa [partial_dropMiddle])).ordinary,
    (h.pair hi p q).doubled h.site (l i) hp he hh⟩

theorem partitions (l : ∀ i, Frame (L i)) (e : f t = E r * v * (across L)ᵀ)
    (u : IsUnit (v*vᴴ)) : SlotTests v where
  joint h' := (h.partition l e u h').1
  site h' := (h.partition l e u h').2.1
  rest h' := (h.partition l e u h').2.2.1
  doubled h' := (h.partition l e u h').2.2.2

end Holant.Layout.Full

import Holant.RecordLayer

/-! # Equal copies for arbitrary simultaneous device types -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)

variable {U X : Type} [Fintype M] [Fintype U] [Fintype X] {Q : U → Port}
    {G : X → Ports (M ⊕ U)} {x : State (oldInput q t Q) G}
    {u : State (newInput g t Q) (Sheets.portList (J ⊕ J) G)}
open Compression.Sheets

def layer (w : Ends (newInput g t Q)) (j : J ⊕ J) : Ends (oldInput q t Q)
  | (.inl i,b) => doubles (g (t i)).e (w (.inl i,b)) j
  | (.inr i,b) => w (.inr (j,i),b)

def MixedCopies (x : State (oldInput q t Q) G)
    (u : State (newInput g t Q) (portList (J ⊕ J) G)) : Prop :=
  ∀ i w, tensor u i (restrictEnds (portList (J ⊕ J) G) w i) =
    ∏ j, tensor x i (restrictEnds G (layer g t w j) i)

variable (wide : ∀ i, 1 < (q (t i)).size)
include wide

omit [Fintype M] [Fintype U] in
theorem marks_layer (e : M ⊕ U) (b : Bool) :
    (∑ i : CopiesAt (J ⊕ J) e, edgeMarks (id : Ends (newInput g t Q) → _) (Sheets.edge e i,b)) =
      ∑ j : J ⊕ J, edgeMarks (fun w => layer g t w j) (e,b) := by
  cases e with
  | inl i =>
    change (∑ _ : Unit, edgeMarks (id : Ends (newInput g t Q) → _) (.inl i,b)) = _
    rw [Fintype.sum_unique]
    exact (togetherPort (g (t i)) (wide i)).law b (fun w : Ends (newInput g t Q) => w (.inl i,b))
  | inr i => rfl

omit [Fintype M] [Fintype U] [Fintype X] in
theorem marks_layers (G : X → Ports (M ⊕ U)) (i : X) :
    siteMarks (portList (J ⊕ J) G) (id : Ends (newInput g t Q) → _) i =
      ∑ j : J ⊕ J, siteMarks G (fun w => layer g t w j) i := by
  unfold siteMarks
  erw [Fintype.sum_sigma]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => marks_layer g t wide ((G i).edge a) ((G i).sign a)

theorem mixed_copies (h : Available k Γ x) :
    ∃ u, Available k Γ u ∧ MixedCopies g t x u := by
  let f (i : X) (w : Ends (newInput g t Q)) :=
    ∏ j, tensor x i (restrictEnds G (layer g t w j) i)
  have a (i : X) : Realized k Γ
      (siteMarks (portList (J ⊕ J) G) (id : Ends (newInput g t Q) → _) i) (f i) := by
    rw [marks_layers g t wide]
    exact Realized.product _ _ (fun j => h.respond (fun w => layer g t w j) i)
  exact synthesize id f a

end Holant.Layout.Network.Faces

import Holant.MixedCopies

/-! # Vertex and open boundary identities of the common heterogeneous copy -/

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

def collectLayers (w : J ⊕ J → Ends (oldInput q t Q)) : Ends (newInput g t Q)
  | (.inl i,b) => (doubles (g (t i)).e).symm fun j => w j (.inl i,b)
  | (.inr (j,i),b) => w j (.inr i,b)

omit [Fintype M] [Fintype U] in
theorem recover_layer (w : J ⊕ J → Ends (oldInput q t Q)) (j : J ⊕ J) :
    layer g t (collectLayers g t w) j = w j := by
  funext z
  obtain ⟨i,s⟩ := z
  cases i with
  | inl i => exact congrFun ((doubles (g (t i)).e).apply_symm_apply (fun k => w k (.inl i,s))) j
  | inr i => rfl

omit [Fintype M] [Fintype U] in
theorem layer_coord (w : J ⊕ J → Ends (oldInput q t Q)) (e : M ⊕ U) (s : Bool)
    (j : CopiesAt (J ⊕ J) e) :
    collectLayers g t w (Sheets.edge e j,s) =
      groupedInput g t Q e (fun k => w k (e,s)) j := by
  cases e <;> rfl

omit [Fintype X] [Fintype M] [Fintype U] in
theorem layer_at (w : J ⊕ J → Ends (oldInput q t Q)) (i : X) :
    restrictEnds (portList (J ⊕ J) G) (collectLayers g t w) i =
      coords g t Q G i (fun k => restrictEnds G (w k) i) :=
  funext fun a => layer_coord g t w ((G i).edge a.1) ((G i).sign a.1) a.2

theorem MixedCopies.rows (h : MixedCopies g t x u) (c : Compression.Closed G) :
    CopiedRows g t x u := by
  intro i f
  let z : J ⊕ J → Compression.Config (oldInput q t Q) G := fun k =>
    Function.update (Classical.arbitrary (Compression.Config (oldInput q t Q) G)) i (f k)
  let w := fun k => coordsAt c (z k)
  have e (k) : restrictEnds G (w k) i = f k := by
    unfold w z
    rw [restrict_coords,Function.update_self]
  have r := h i (collectLayers g t w)
  simp only [recover_layer,e] at r
  have a := layer_at (G := G) g t w i
  simp only [e] at a
  exact (congrArg (tensor u i) a.symm).trans r

theorem MixedCopies.entry (h : MixedCopies g t x u) :
    copiedEntry (sections (p := portAt q t) (deviceAt g t)) x u := by
  intro a b w
  have e (j : J ⊕ J) :
      layer g t (patch (P := packed g t) a b (distribute (J ⊕ J) Q w)) j =
        patch (P := portAt q t) (fun i => doubles (g (t i)).e (a i) j)
          (fun i => doubles (g (t i)).e (b i) j) (w j) := by
    funext p
    obtain ⟨i,s⟩ := p
    cases i <;> cases s <;> rfl
  simp only [slice,of_apply,raw,h _ _,e]
  exact Finset.prod_comm

end Holant.Layout.Network.Faces

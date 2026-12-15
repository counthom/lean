import Holant.PowerBlock
import Holant.TiedRetained

/-! # The unmeasured, grouped and resolved systems of sectors -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Refinement
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I U X : Type} [Fintype M] [Fintype U] [Fintype X] {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)
    {Q : U → Port} {S : U → Edge} {G : X → Ports (M ⊕ U)}

abbrev oldEdge {P : Port} (d : Device k Γ P.wire v) : Edge :=
  ⟨P,⟨d.B,d.D,(fun b => d.S.into b 1),⟨d.S.put,d.S.read⟩,
    ⟨d.S.same,fun i => by rw [Corners.into,Matrix.mul_one],
      fun _ _ h => d.S.into_other h _ _⟩,d.total⟩⟩

abbrev before (S : U → Edge) := edges (fun i => oldEdge (P := q (t i)) (g (t i))) S

abbrev after (S : U → Edge) := edges (equalBank g t) (copies (J ⊕ J) S)

def blocks (S : U → Edge) :
    BlocksOf (Tied.Grouped.wires (J ⊕ J) (before g t S)) (after g t S)
  | .inl i,b => (g (t i)).powerBlock b
  | .inr a,s => Block.self (S a.2) s

omit [Fintype X] [Fintype M] [Fintype U] in
theorem before_labels {D : Ops (physicalTypes S) Q} (h : Usable k Γ D)
    (G : X → Ports (M ⊕ U)) : Nonempty (LabelsFor k Γ (before g t S) G) := by
  apply choose_labels
  rintro (i | j)
  · let d := g (t i)
    exact ⟨Holant.label _ d.id,d.labels.alphabet,d.labels.controlDraw true⟩
  exact (h.data j).shown

abbrev lineCover (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)
    (S : U → Edge) (G : X → Ports (M ⊕ U)) :=
  LabelsFor k Γ (after g t S) (Sheets.portList (J ⊕ J) G)

end Holant.Layout.Network.Faces

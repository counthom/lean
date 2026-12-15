import Holant.LetterFork
import Holant.ProgramSplit

/-! # The finite list of physical lines needed for a recorded measurement -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Strand
variable {Γ : Menu} {k : Subfield ℂ} {ls : List LineType} {ps : List Port} {C : Edge}
    {M U X : Type} [Fintype M] [Fintype U] [Fintype X] {A : M → Edge} {Q : U → Port}
    {G : X → Ports (M ⊕ U)}

structure Recorded (k : Subfield ℂ) (Γ : Menu) (ls : List LineType) (C : Edge) : Prop where
  shows : Shown k Γ C.port.wire C.sectors.P
  split : ∃ T : System C.port, T.Legal k Γ ∧
    Refinement.Contains (p := C.port) C.sectors T.whole.sectors ∧
    (∀ i, T.part i ∈ ls.map LineType.port) ∧ Fintype.card T.K ≤ 2

theorem Recorded.keep (h : Recorded k Γ ls C) {ms : List LineType} (t : ∀ l ∈ ls, l ∈ ms) :
    Recorded k Γ ms C := by
  obtain ⟨T,g,u,e,b⟩ := h.split
  exact ⟨h.shows,T,g,u,fun i => List.map_subset _ t (e i),b⟩

namespace Recorder
variable {I W : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype W] [DecidableEq W]
  {w : Bundle W} {P : I → Sq W} (d : Carrier k Γ w P)

def lines : List LineType := [d.line,register d.label.choose]

omit [DecidableEq W] in
theorem ready : AvailableLines k Γ (lines d) := by
  intro l m
  rcases List.mem_cons.mp m with rfl|m
  · exact d.line_family
  obtain rfl := List.mem_singleton.mp m
  exact register_ready d.label.choose_spec.1

omit [DecidableEq W] in
theorem recorded (hg : Γ.over k) : Recorded k Γ (lines d) d.edge := by
  obtain ⟨T,h,u,m,e⟩ := record_exists hg d.q d.sectors (id : I → I)
    d.label.choose_spec.1 d.label.choose_spec.2 d.resolution
  refine ⟨d.label,T,h,u,?_,e.le⟩
  intro j
  rcases m j with l|l
  · exact List.mem_map.mpr ⟨d.line,by simp [lines],l.symm⟩
  exact List.mem_map.mpr ⟨register d.label.choose,by simp [lines],l.symm⟩

end Recorder
end Holant.Layout.Network.Faces

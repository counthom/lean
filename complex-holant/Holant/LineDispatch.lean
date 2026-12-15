import Holant.LineInventory
import Holant.JointStep

/-! # The finite line inventory of a heterogeneous measurement -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port} {ls ms : List LineType}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {ps rs qs : List Port} {b : ℕ} (s : Schedule k Γ v ps rs qs b)

def Stage.enlarge (a : Stage k Γ Δ ls ms) (e : Extends k Δ Ω) : Stage k Γ Ω ls ms :=
  ⟨a.step.trans (.enlarge e),a.u,a.limit,a.preserved,List.Subset.trans a.names e.keep,
    a.carried,a.lines.keep e,a.free.later (Passage.enlarge e).reach⟩

theorem Thin.prepared (h : Thin k Γ p) : PreparedThin k Γ p := by
  let s := Compression.oneSector p
  refine ⟨s,fun _ => p.wire,⟨⟨h.family.label,?_⟩,fun _ => h.2,fun _ => h.2⟩,fun _ => h.1⟩
  intro Δ e
  have t := h.family.resolution.trace_one
  change AllReversed k Δ p.wire (oneLine p).proj ∧
    AllReversed k Δ (p.wire ⊙ₕ p.wire) (double (oneLine p).proj)
  refine ⟨line_tests t,line_tests (P := double (oneLine p).proj) (fun i => ?_)⟩
  change Matrix.trace ((oneLine p).proj i ⊗ₖ (oneLine p).proj i) = 1
  rw [trace_kronecker,t,one_mul]

namespace Schedule
open Network.Faces

abbrev measuredAt (i : s.Types) := s.measured.get i

theorem singles : ∃ ls, AvailableLines k Γ ls ∧
    ∀ i, ¬ 1 < (s.measuredAt i).size → Reusable k Γ ls (s.measuredAt i) := by
  let Z := {i : s.Types // ¬ 1 < (s.measuredAt i).size}
  let p := fun i : Z => s.measuredAt i.val
  have a (i : Z) : Thin k Γ (p i) := by
    refine ⟨?_,on_wire (q := s.measuredAt) s.device i.val⟩
    exact Nat.le_antisymm (Nat.le_of_not_gt i.property)
      (Fintype.card_pos_iff.mpr (p i).wire.nonempty)
  obtain ⟨ls,h,r⟩ := line_inventory p (fun i => (a i).prepared)
  exact ⟨ls,h,fun i e => r ⟨i,e⟩⟩

def registers := Finset.univ.toList.flatMap fun i : s.Types =>
  Recorder.lines (s.device i).orientedCarrier

theorem registers_ready : AvailableLines k Γ s.registers := by
  intro l m
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp m
  exact Recorder.ready (s.device i).orientedCarrier _ e

theorem registers_cover (hg : Γ.over k) (i : s.Types) :
    Recorded k Γ s.registers (s.device i).orientedCarrier.edge :=
  (Recorder.recorded _ hg).keep (fun _ m => List.mem_flatMap.mpr ⟨i,by simp,m⟩)

end Schedule
end Holant.Tower

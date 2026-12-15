import Holant.PhaseCarry

/-! # The finite list of line types in each branch -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {ps rs qs : List Port} {b : ℕ}

namespace Carrier
variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [Nonempty I] [DecidableEq I]
  {w : Bundle W} {P : I → Sq W} (d : Carrier k Γ w P)

def line : LineType := ⟨d.q,I,d.Q⟩

omit [DecidableEq W] in
theorem line_family : LineFamily k Γ d.line.port.wire d.line.proj :=
  ⟨d.label,d.resolution⟩

end Carrier

namespace Schedule
variable (s : Schedule k Γ v ps rs qs b)

def leftLines := List.ofFn (fun i => (s.device i).supportCarrier.line)
def rightLines := List.ofFn (fun i => (s.device i).valueCarrier.line)

theorem left_ready : AvailableLines k Γ s.leftLines := by
  intro l hl
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  exact (s.device i).supportCarrier.line_family

theorem right_ready : AvailableLines k Γ s.rightLines := by
  intro l hl
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  exact (s.device i).valueCarrier.line_family

end Schedule

variable {ls : List LineType}

theorem ResidualList.with_lines (h : ResidualList k Γ ps) (e : AvailableLines k Γ ls) :
    ResidualList k Γ (ps ++ ls.map LineType.port) :=
  fun p hp => (List.mem_append.mp hp).elim (h p) (e.terminal p)

theorem ResidualList.keep (h : ResidualList k Γ ps) (e : Extends k Γ Δ) : ResidualList k Δ ps := by
  intro q hq
  obtain ⟨s,m⟩ := h q hq
  exact ⟨s,m.shown.keep e,fun f => m.tests (e.trans f)⟩

theorem Ready.keep (h : Ready k Γ ps) (e : Extends k Γ Δ) : Ready k Δ ps :=
  fun q hq => Draw.mono e.keep (h q hq)

end Holant.Tower

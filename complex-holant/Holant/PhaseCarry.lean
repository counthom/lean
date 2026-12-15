import Holant.PhaseTerminals

/-!
# Transporting all existing line types through one common orbit limit

A line type records both the physical port and its actual labelled
rank-one projections. No choice from an earlier stage is discarded
when the ordinary types change at a later stage.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}

structure LineType where
  port : Port
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  [ni : Nonempty I]
  proj : I → Sq port.ι

attribute [instance] LineType.fi LineType.di LineType.ni

def LineType.change (d : LineType) (Q : d.I → Sq d.port.ι) : LineType := {d with proj := Q}

def AvailableLines (k : Subfield ℂ) (Γ : Menu) (ls : List LineType) :=
  ∀ d ∈ ls, LineFamily k Γ d.port.wire d.proj

def TransportLines (Γ : Menu) (u : Values Γ) : List LineType → List LineType → Prop :=
  List.Forall₂ (fun d f => ∃ Q, f = d.change Q ∧
    ∀ i, Carries Γ u d.port.wire (d.proj i) (Q i))

variable {ls ms : List LineType}

theorem AvailableLines.keep (h : AvailableLines k Γ ls) (e : Extends k Γ Δ) :
    AvailableLines k Δ ls := fun d hd => (h d hd).keep e

theorem AvailableLines.append (h : AvailableLines k Γ ls) (f : AvailableLines k Γ ms) :
    AvailableLines k Γ (ls ++ ms) :=
  fun d hd => (List.mem_append.mp hd).elim (h d) (f d)

theorem AvailableLines.terminal (h : AvailableLines k Γ ls) :
    ResidualList k Γ (ls.map LineType.port) := by
  intro p hp
  obtain ⟨d,x,rfl⟩ := List.mem_map.mp hp
  exact sector_data (h d x).residual

theorem AvailableLines.transport (h : AvailableLines k Γ ls) (hg : Γ.over k)
    {u : Values Γ} (hu : inOrbitClosure Γ u) (ho : Ω.over k) (hm : changed Γ u ⊆ Ω) :
    ∃ (Δ : Menu) (ms : List LineType), Extends k Ω Δ ∧ AvailableLines k Δ ms ∧
      TransportLines Γ u ls ms := by
  induction ls with
  | nil => exact ⟨Ω,[],.start ho,by simp [AvailableLines],List.Forall₂.nil⟩
  | cons d ls ih =>
    obtain ⟨Λ,ms,e,l,t⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have co : (changed Γ u).over k := fun z hz => ho z (hm hz)
    have h₀ := h d List.mem_cons_self
    obtain ⟨i,s,x⟩ := h₀.label
    obtain ⟨Δ,j,r,z⟩ := restore_from s hu co (List.Subset.trans hm e.keep) e.over
    obtain ⟨Q,q,y,_⟩ := z.exposed hu hg s x
    refine ⟨Δ,d.change Q :: ms,e.trans r,?_,List.Forall₂.cons ⟨Q,rfl,y⟩ t⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|b
    · exact ⟨⟨j,z.alphabet hu s,q⟩,h₀.transport hu y⟩
    exact (l w b).keep r

structure Stage (k : Subfield ℂ) (Γ Δ : Menu) (ls ms : List LineType) where
  step : Passage k Γ Δ
  u : Values Γ
  limit : inOrbitClosure Γ u
  preserved : SameClosed k Γ u
  names : changed Γ u ⊆ Δ
  carried : TransportLines Γ u ls ms
  lines : AvailableLines k Δ ms
  free : NoQ k Δ

theorem stage (e : Passage k Γ Ω) (hg : Γ.over k) (hq : NoQ k Γ) (h : AvailableLines k Γ ls) :
    ∃ (Δ : Menu) (ms : List LineType), Extends k Ω Δ ∧ Nonempty (Stage k Γ Δ ls ms) := by
  obtain ⟨u,hu,hm⟩ := e.limit
  obtain ⟨Δ,ms,f,b,t⟩ := h.transport hg hu e.reach.over hm
  have g := e.trans (.enlarge f)
  exact ⟨Δ,ms,f,⟨⟨g,u,hu,preserve_closed k hu,List.Subset.trans hm f.keep,t,b,hq.later g.reach⟩⟩⟩

end Holant.Tower

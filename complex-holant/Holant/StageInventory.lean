import Holant.LineDispatch
import Holant.ReindexReturn

/-! # Fixing a common set of ordinary and line outputs before choosing a graph -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port} {ls ms : List LineType}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {ps rs qs : List Port} {b : ℕ} (s : Schedule k Γ v ps rs qs b)
namespace Schedule
open Network.Faces
variable {ns : List LineType}

structure Inventory (ls ns : List LineType) : Prop where
  available : AvailableLines k Γ ns
  old : ∀ p ∈ ls.map LineType.port, Reusable k Γ ns p
  single : ∀ i, ¬ 1 < (s.measuredAt i).size → Reusable k Γ ns (s.measuredAt i)
  recorded : ∀ i, Recorded k Γ ns (s.device i).orientedCarrier.edge

theorem inventory (hg : Γ.over k) (t : AvailableLines k Γ ms)
    (r : ∀ p ∈ ls.map LineType.port, Reusable k Γ ms p) :
    ∃ ns, Inventory s ls ns := by
  obtain ⟨l,u,g⟩ := s.singles
  refine ⟨ms ++ l ++ s.registers,(t.append u).append s.registers_ready,?_,?_,?_⟩
  · intro p h
    exact (r p h).mono (by intro x m; simp [m])
  · intro i h
    exact (g i h).mono (by intro x m; simp [m])
  intro i
  exact (s.registers_cover hg i).keep (List.subset_append_right _ _)

variable {s} {X : Type} [Fintype X] {D : Diagram X}

def MeasurableAt (s : Schedule k Γ v ps rs qs b) (p : Port) :=
  ∃ i : s.Types, p = s.measuredAt i ∧ 1 < (s.measuredAt i).size

def SelectedAt (s : Schedule k Γ v ps rs qs b) (ls : List LineType) (p : Port) :=
  p ∉ ls.map LineType.port ∧ p ∉ rs ∧ s.MeasurableAt p

theorem ordinary_at (h : Diagram.Input k Γ ps ls D) (e : D.E)
    (a : SelectedAt s ls (D.W e)) : D.Full e :=
  (Or.resolve_right (h.types e) a.1).2

def Reserve (k : Subfield ℂ) (Γ : Menu) (qs : List Port) (ns : List LineType)
    (p : Port) (full : Prop) :=
  ∃ (z : Layout.Sectors p.ι) (u : ∀ j, Bundle (z.V j)), Prepared k Γ p z u ∧
    (∀ i, port (u i) ∈ qs ∨ port (u i) ∈ ns.map LineType.port) ∧
    (full ∨ ∀ j, Fintype.card (z.V j) = 1)

theorem reserve_line (h : Reusable k Γ ns p) (full : Prop) : Reserve k Γ qs ns p full := by
  obtain ⟨z,u,h,t,a⟩ := h
  exact ⟨z,u,h,fun i => Or.inr (a i),Or.inr t⟩

/-- The basis is chosen separately for each retained port type, before the graph. -/
theorem Inventory.reserve (w : Inventory s ls ns) (p : Port)
    (known : p ∈ ps ∨ p ∈ ls.map LineType.port) (a : ¬SelectedAt s ls p) :
    Reserve k Γ qs ns p (p ∉ ls.map LineType.port) := by
  by_cases m : p ∈ ls.map LineType.port
  · exact reserve_line (w.old _ m) _
  by_cases u : p ∈ rs
  · obtain ⟨z,v,g,b⟩ := s.retained _ u
    exact ⟨z,v,g,fun i => Or.inl (b i),Or.inl m⟩
  have r := (List.mem_append.mp (s.cover.mem_iff.mp (known.resolve_right m))).resolve_right u
  obtain ⟨i,g⟩ := List.mem_iff_get.mp r
  have v := w.single i (fun b => a ⟨m,u,i,g.symm,b⟩)
  exact reserve_line (g ▸ v) _

end Schedule
end Holant.Tower

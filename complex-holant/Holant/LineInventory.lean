import Holant.LinePreparation

/-! # A common extension and a fixed finite list for all the old lines -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port} {ls ms : List LineType}
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {P : I → Sq p.ι}

def Reusable (k : Subfield ℂ) (Γ : Menu) (ms : List LineType) (p : Port) : Prop :=
  ∃ (s : Layout.Sectors p.ι) (u : ∀ i, Bundle (s.V i)), Prepared k Γ p s u ∧
    (∀ i, Fintype.card (s.V i) = 1) ∧ ∀ i, port (u i) ∈ ms.map LineType.port

theorem Reusable.mono (h : Reusable k Γ ls p) (e : ls ⊆ ms) : Reusable k Γ ms p := by
  obtain ⟨s,u,v,f,t⟩ := h
  exact ⟨s,u,v,f,fun i => List.map_subset _ e (t i)⟩

theorem Reusable.keep (h : Reusable k Γ ls p) (e : Extends k Γ Δ) : Reusable k Δ ls p := by
  obtain ⟨s,u,v,f,t⟩ := h
  exact ⟨s,u,v.keep e,f,t⟩

theorem PreparedThin.inventory (h : PreparedThin k Γ p) :
    ∃ ms, AvailableLines k Γ ms ∧ Reusable k Γ ms p := by
  obtain ⟨s,u,r,b⟩ := h
  refine ⟨(children s u).map oneLine,?_,s,u,r,b,?_⟩
  · intro l m
    obtain ⟨q,a,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,rfl⟩ := (mem_children _ _).mp a
    exact Thin.family (p := port (u i)) ⟨b i,r.wire i⟩
  intro i
  exact List.mem_map.mpr ⟨oneLine (port (u i)),List.mem_map.mpr
    ⟨port (u i),(mem_children _ _).mpr ⟨i,rfl⟩,rfl⟩,rfl⟩

theorem line_inventory {Z : Type} [Fintype Z] (p : Z → Port)
    (a : ∀ i, PreparedThin k Γ (p i)) :
    ∃ ms, AvailableLines k Γ ms ∧ ∀ i, Reusable k Γ ms (p i) := by
  choose L s r using fun i => (a i).inventory
  let ms := Finset.univ.toList.flatMap L
  have t (i : Z) : L i ⊆ ms := fun _ h => List.mem_flatMap.mpr ⟨i,by simp,h⟩
  refine ⟨ms,?_,fun i => (r i).mono (t i)⟩
  intro l m
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp m
  exact s i l e

theorem AvailableLines.prepare (hg : Γ.over k) (h : AvailableLines k Γ ls) :
    ∃ Δ ms, Extends k Γ Δ ∧ AvailableLines k Δ ms ∧
      ∀ p ∈ ls.map LineType.port, Reusable k Δ ms p := by
  let f (i : Fin ls.length) := (ls.get i).port
  have step (i : Fin ls.length) {Ω} (e : Extends k Γ Ω) :
      ∃ Δ, Extends k Ω Δ ∧ PreparedThin k Δ (f i) :=
    prepare_thin e.over ((h _ (List.get_mem ls i)).keep e)
  obtain ⟨Δ,e,b⟩ := finite_extensions hg (fun i Ω => PreparedThin k Ω (f i))
    (fun _ _ _ a f => a.keep f) step
  obtain ⟨ms,u,r⟩ := line_inventory f b
  refine ⟨Δ,ms,e,u,?_⟩
  intro p t
  obtain ⟨l,m,rfl⟩ := List.mem_map.mp t
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  exact r i

end Holant.Tower

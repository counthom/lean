import Holant.PhysicalOrbit

/-!
# Moving a graph with the fixed menu

The tensors at the target are still in the physical cones. Fullness
and the value follow by the orbit argument for separate edge tags.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}

theorem Available.limit (h : Available k Γ x) {v : Values Γ}
    (hv : inOrbitClosure Γ v) (t : changed Γ v ⊆ Δ) :
    ∃ y : State W G, Available k Δ y ∧ Limit x y := by
  choose p d using h
  choose D r u using fun i => (d i).transport hv t
  let y := pack W G (fun i => D i ∘ (p i).place)
  have f (i : X) : tensor y i ∘ (p i).place.symm = D i := by
    unfold y
    rw [tensor_pack,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  refine ⟨y,fun i => ⟨p i,by rw [f]; exact u i⟩,physical_limit p hv fun i => ?_⟩
  rw [f]
  exact r i

theorem Available.passage (h : Available k Γ x) (t : Passage k Γ Δ) (c : Closed G) :
    ∃ y : State W G, Available k Δ y ∧ Limit x y ∧ closedValue y = closedValue x ∧
      (∀ i j, Returns x i j () ↔ Returns y i j ()) ∧ (FullCuts x ↔ FullCuts y) := by
  obtain ⟨v,hv,m⟩ := t.limit
  obtain ⟨y,d,r⟩ := h.limit hv m
  exact ⟨y,d,r,r.value c,fun _ _ => ⟨fun e => e.transport r,fun e => e.lift r⟩,
    fun e => e.transport r,fun e i j s => (e i j s).lift r⟩

end Holant.Layout.Compression

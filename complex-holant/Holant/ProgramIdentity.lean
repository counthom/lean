import Holant.ProgramGraph

/-!
# Identities on every physical edge in use

A full slot witnesses a nonzero cone point. Any boundary supporting
such a point has an actual drawing and hence all its identity wires.
This removes the need to assume identities on unused child types.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]

namespace Diagram
variable {D : Diagram X}

theorem uses_packing {A : Type} {a : Bundle A} {x : A → ℂ}
    (h : InCone k Γ a x) (t : x ≠ 0) : Live Γ a := by
  by_contra v
  have g : Space k Γ a ≤ ⊥ := Submodule.span_le.mpr (fun _ z => (v (live_draw z)).elim)
  exact t (Submodule.mem_bot ℂ |>.mp (g h.span))

omit [Fintype X] in
theorem live_at {I : Type} [Fintype I] [DecidableEq I] {U : I → Type}
    {u : ∀ i, Bundle (U i)} {p : Packing u} (h : Live Γ p.slots) (i : I) :
    Live Γ (u i) := by
  rw [live_ports,p.ports,sum_others _ i] at h
  exact (live_ports _).mpr fun z hz => h z (Multiset.mem_add.mpr (.inl hz))

theorem Full.live {e : D.E} (f : D.Full e) (h : Compression.Available k Γ D.state) :
    Live Γ (D.W e).wire := by
  obtain ⟨⟨i,j⟩,r⟩ := D.closed.surjective (e,true)
  obtain ⟨rfl,s⟩ := Prod.mk.inj r
  have w : Residual.SectorWords.Covers (words D.state i) j :=
    fun _ => (f i j rfl).supported
  obtain ⟨⟨t,_⟩⟩ := w.hit ()
  obtain ⟨p,g⟩ := h i
  have u : Live Γ p.slots := uses_packing g (by
    intro b
    apply t.property
    funext a
    exact (congrArg (Compression.tensor D.state i) (p.place.symm_apply_apply a)).symm.trans
      (congrFun b (p.place a)))
  have v := live_at (p := p) u j
  change (D.G i).sign j = true at s
  rw [Compression.incidence,s,Bundle.side_t] at v
  exact v

theorem Input.wire (h : Input k Γ ps ls D) (lines : AvailableLines k Γ ls)
    (hg : Γ.over k) (e : D.E) : Has k Γ (D.W e).wire 1 := by
  rcases h.types e with ⟨_,f⟩|m
  · exact (f.live h.available).identity
  obtain ⟨l,u,g⟩ := List.mem_map.mp m
  rw [← g,← (lines l u).resolution.complete]
  exact (lines l u).label.sum hg

end Diagram
end Holant.Tower

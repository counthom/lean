import Holant.PhaseCarrier

/-!
# Terminal line types and their persistence under later choices

The topological limit preserves the rank of these idempotents because
it preserves their traces. It also preserves the whole indexed family.
-/

open Matrix
noncomputable section
namespace Holant.Measurement
open Classical Tower
variable {Γ Δ : Menu} {k : Subfield ℂ} {W J : Type} [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Nonempty J] {w : Bundle W} {v : J → J ⊕ J → ℤ}

namespace Device
variable (d : Device k Γ w v)

def supportCarrier : Carrier k Γ (d.u ⊙ₕ d.u) (d.S.aligned d.P d.e v) :=
  (Carrier.exists_of_named d.left ((d.S.replicas (doubles d.e)).resolution
    (G := fun b => J → d.G b) (P := fun b => (d.P b).measurement v) d.resolve)).some

def valueCarrier : Carrier k Γ (ends w) (d.S.mixed d.P) :=
  (Carrier.exists_of_named d.right (d.S.mixed_partial d.P)).some

end Device
end Holant.Measurement

namespace Holant.Tower
open Classical Replica Measurement
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {A I : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [Nonempty I] [DecidableEq I] {a : Bundle A} {P Q : I → Sq A}

structure LineFamily (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (P : I → Sq A) : Prop where
  label : Shown k Γ a P
  resolution : Measurement.Resolution P

omit [DecidableEq I] [Nonempty I] in
theorem LineFamily.keep (h : LineFamily k Γ a P) (e : Extends k Γ Δ) : LineFamily k Δ a P :=
  ⟨h.label.keep e,h.resolution⟩

omit [DecidableEq I] in
theorem LineFamily.residual (h : LineFamily k Γ a P) : ResidualWire k Γ a :=
  line_wire h.label h.resolution

omit [Nonempty I] [DecidableEq I] in
theorem LineFamily.transport (h : LineFamily k Γ a P) {u : Values Γ}
    (hu : inOrbitClosure Γ u) (x : ∀ i, Carries Γ u a (P i) (Q i)) :
    Measurement.Resolution Q := by
  have r := h.resolution
  have g : Partition P := ⟨fun i j => by
    split
    · subst j
      exact r.idempotent i
    exact r.disjoint _ _ ‹_›,r.partial_resolution.nonzero,r.complete⟩
  have p := g.carry hu x
  exact ⟨p.sep.idem,fun i j e => by rw [p.sep,ite_eq_right e],p.total,
    fun i => rank_one_of_idempotent (p.sep.idem _) ((x i).trace hu |>.trans (r.trace_one _))⟩

omit [Nonempty I] in
theorem LineFamily.later (h : LineFamily k Γ a P) (hg : Γ.over k)
    (e : Passage k Γ Ω) :
    ∃ (u : Values Γ) (Δ : Menu) (Q : I → Sq A),
      inOrbitClosure Γ u ∧ changed Γ u ⊆ Ω ∧ Extends k Ω Δ ∧
        (∀ i, Carries Γ u a (P i) (Q i)) ∧ LineFamily k Δ a Q := by
  obtain ⟨u,hu,m⟩ := e.limit
  have ho : (changed Γ u).over k := fun z hz => e.reach.over z (m hz)
  obtain ⟨i,s,x⟩ := h.label
  obtain ⟨Δ,j,d,z⟩ := restore_from s hu ho m e.reach.over
  obtain ⟨Q,q,y,_⟩ := z.exposed hu hg s x
  exact ⟨u,Δ,Q,hu,m,d,y,⟨j,z.alphabet hu s,q⟩,h.transport hu y⟩

end Holant.Tower

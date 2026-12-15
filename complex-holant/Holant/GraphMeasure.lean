import Holant.GraphSelection

/-!
# An occupied measurement on the original diagram

The same device acts on every edge of the selected type. Each
summand is a physical graph over the original list. Its remaining
cuts may be deficient, so the subsequent step can compress them.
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
open Measurement Compression.Fusion
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {d : Device k Γ p.wire v}

structure MeasuredStep (ps : List Port) (D : Diagram X) (d : Device k Γ p.wire v) where
  hit : Nonempty (D.Hits p)
  large : 1 < p.size
  installed : d.Installed ps
  source : SupportedOn k Γ ps D
  ready : Ready k Γ ps
  layers : ∀ b : D.Hits p → d.B,
    Fusion.Layer d ps b (D.sorted_closed p) (D.sortedState p) D.degree

theorem SupportedOn.measure (h : SupportedOn k Γ ps D) (r : Ready k Γ ps)
    (u : ∃ i, D.W i = p) (l : 1 < p.size) (a : d.Installed ps) :
    Nonempty (MeasuredStep ps D d) := by
  obtain ⟨i,f⟩ := u
  let n : Nonempty (D.Hits p) := ⟨i,f⟩
  have g : Has k Γ p.wire 1 := r p (f ▸ h.2 i)
  exact ⟨n,l,a,h,r,fun b => (make_layer d b (D.sorted_closed p) (D.sorted_degree p)
    (D.sorted_available p h.1) g a).some⟩

namespace MeasuredStep
variable (s : MeasuredStep ps D d) (b : D.Hits p → d.B)

abbrev branch (j : Fusion.Rays d b) := (s.layers b).child j
abbrev divisor := (s.layers b).arrangement.factor

theorem divisor_ne : s.divisor b ≠ 0 := (s.layers b).arrangement.factor_ne

theorem supported (j : Fusion.Rays d b) : SupportedOn k Γ ps (s.branch b j) :=
  (s.layers b).supported (fun i => s.source.2 i.val) s.ready j

theorem decrease (j : Fusion.Rays d b) : (s.branch b j).potential < D.potential := by
  let n := s.hit
  exact ((s.layers b).decrease s.large j).trans_eq (D.sorted_potential p)

theorem edges (j : Fusion.Rays d b) : Fintype.card (s.branch b j).E = Fintype.card D.E :=
  D.sorted_card p

theorem arity (j : Fusion.Rays d b) (i : X) :
    (s.branch b j).arity i ≤ Fusion.capacity d D.degree * D.degree :=
  (s.layers b).arity (D.sorted_degree p) j i

theorem total : D.scalar = ∑ t : D.Hits p → d.B, (∑ j, (s.branch t j).scalar) / s.divisor t := by
  apply (D.sorted_scalar p).symm.trans
  apply (sector_total d (D.sorted_closed p) (D.sortedState p)).symm.trans
  exact Finset.sum_congr rfl fun t _ => (s.layers t).sum

end MeasuredStep
end Diagram
end Holant.Tower

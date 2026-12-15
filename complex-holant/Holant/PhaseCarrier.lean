import Holant.PhaseSplit
import Holant.GraphCircuits

/-!
# Each line measurement supplies a terminal graph edge

The sector indices on that edge are the named measurement labels.
Composing its inclusion and retraction with the two exposed converters
recovers the original ambient projection, including its normalization.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
open scoped Kronecker

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [Nonempty I]
  {w : Bundle W} {P : I → Sq W}

omit [Nonempty I] in
theorem line_cuts (r : Measurement.Resolution P) :
    ∃ c : Cuts W (fun _ : I => Fin 1), CutBasis P c := by
  have he (i : I) : ∃ (E : Matrix W (Fin 1) ℂ) (R : Matrix (Fin 1) W ℂ),
      E * R = P i ∧ R * E = 1 := by
    have e := split_idempotent (r.idempotent i)
    rw [r.rank i] at e
    exact e
  choose E R hr he using he
  exact ⟨⟨E,R⟩,he,hr,r.disjoint⟩

structure Carrier (k : Subfield ℂ) (Γ : Menu) (w : Bundle W) (P : I → Sq W) where
  q : Port
  E : Matrix W q.ι ℂ
  R : Matrix q.ι W ℂ
  image : E * R = ∑ i, P i
  retract : R * E = 1
  put : HasMap k Γ w q.wire E
  read : HasMap k Γ q.wire w R
  Q : I → Sq q.ι
  label : Shown k Γ q.wire Q
  resolution : Measurement.Resolution Q
  c : Cuts q.ι (fun _ : I => Fin 1)
  laws : CutBasis Q c
  recover : ∀ i, E * Q i * R = P i

namespace Carrier
variable (d : Carrier k Γ w P)

def sectors : Layout.Sectors d.q.ι :=
  ⟨I,fun _ => Fin 1,d.Q,d.c,d.laws,d.resolution.complete⟩

def edge : Edge := ⟨d.q,d.sectors⟩

omit [DecidableEq W] in
theorem residual : ResidualData k Γ d.edge.port.wire d.edge.sectors := by
  refine ⟨d.label,?_⟩
  intro Δ e
  change AllReversed k Δ d.q.wire d.Q ∧ AllReversed k Δ (d.q.wire ⊙ₕ d.q.wire) (double d.Q)
  refine ⟨line_tests d.resolution.trace_one,line_tests (fun i => ?_)⟩
  rw [double,trace_kronecker,d.resolution.trace_one,one_mul]

omit [DecidableEq W] [Nonempty I] in
theorem through (i : I) : (d.E * d.c.E i) * (d.c.R i * d.R) = P i := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (d.c.E i),d.laws.proj,← Matrix.mul_assoc,d.recover]

omit [DecidableEq W] in
theorem exists_of_named [DecidableEq I] (h : NamedLines k Γ w P) (r : PartialResolution P) :
    Nonempty (Carrier k Γ w P) := by
  obtain ⟨q,E,R,h₁,h₂,u,t,s,b,_⟩ := named_wire h
  obtain ⟨c,l⟩ := line_cuts b
  refine ⟨⟨q,E,R,h₁,h₂,u,t,_,s,b,c,l,fun i => ?_⟩⟩
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h₁,r.left,Matrix.mul_assoc,h₁,r.right]

end Carrier
end Holant.Tower

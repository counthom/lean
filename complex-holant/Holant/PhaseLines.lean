import Holant.LineControls
import Holant.PhaseWeight

/-!
# Measured lines are terminal residual types

On a one-dimensional sector the reversed trace identity holds on
arbitrary entries. Taking the matched square keeps dimension one.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
open Residual
open scoped Kronecker

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] {w : Bundle A} {P : I → Sq A}

omit [DecidableEq A] [Fintype I] in
theorem line_tests (h : ∀ i, (P i).trace = 1) : AllReversed k Γ w P := by
  intro V _ _ _ c b D B _ _ _ _ _ d J L F G _ _ _ i j l
  have he := h i
  rw [← b.proj,trace_mul_comm,b.retract,trace_one] at he
  exact line_trace (by exact_mod_cast he) _ _

theorem line_wire [Nonempty I] (s : Shown k Γ w P) (r : Measurement.Resolution P) :
    ResidualWire k Γ w := by
  refine ⟨I,inferInstance,inferInstance,P,s,?_,r.partial_resolution.nonzero,r.complete,?_⟩
  · intro i j
    split
    · subst j
      exact r.idempotent i
    exact r.disjoint i j ‹i ≠ j›
  · intro Δ e
    refine ⟨line_tests r.trace_one,line_tests (fun i => ?_)⟩
    rw [double,trace_kronecker,r.trace_one,one_mul]

omit [DecidableEq A] in
/-- A named family on a possibly proper support supplies an actual
residual wire in the same list. Its exposed labels are the given lines. -/
theorem named_wire [Nonempty I] [DecidableEq I] (h : NamedLines k Γ w P) :
    ∃ (q : Port) (E : Matrix A q.ι ℂ) (R : Matrix q.ι A ℂ),
      E * R = ∑ i, P i ∧ R * E = 1 ∧ HasMap k Γ w q.wire E ∧ HasMap k Γ q.wire w R ∧
      Shown k Γ q.wire (fun i => R * P i * E) ∧
      Measurement.Resolution (fun i => R * P i * E) ∧ ResidualWire k Γ q.wire := by
  obtain ⟨B,f,d,b,u,E,R,n,g,r,x,y,l,t⟩ := h
  have s : Shown k Γ u (fun i => R * P i * E) := ⟨_,l.alphabet,l.controlDraw true⟩
  exact ⟨port u,E,R,g,r,x,y,s,t,line_wire s t⟩

def Thin (k : Subfield ℂ) (Γ : Menu) (q : Port) := q.size = 1 ∧ Has k Γ q.wire 1

theorem Thin.keep (h : Thin k Γ q) (e : Extends k Γ Δ) : Thin k Δ q :=
  ⟨h.1,Draw.mono e.keep h.2⟩

theorem Thin.residual (h : Thin k Γ q) : ResidualWire k Γ q.wire := by
  let P : Unit → Sq q.ι := fun _ => 1
  have s : Shown k Γ q.wire P := ⟨Bundle.empty,Alphabet.empty,Exposed.constant h.2⟩
  apply line_wire s
  exact ⟨fun _ => by simp [P,IsIdempotentElem],fun _ _ g => (g (Subsingleton.elim _ _)).elim,
    by simp [P],fun _ => by simpa only [P,Matrix.rank_one] using h.1⟩

end Holant.Tower

import Holant.MovingAction

/-!
# Compression commutes with the common orbit limit

Every projected label and every return uses the same point of the
orbit closure. The determinant open set includes that point, even
if the graph is empty.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}
variable {J F : Rect W V} {L : Rect V W} {P Q : Rect W W} {c : Closed G}

variable {v : Values (catalogue x)}

theorem replay_state (h : Follows (wires W G) x y v) :
    ∃ B : Values (catalogue x) → State W G,
      (∀ i a, PolyFn (coords (catalogue x)) (fun w => B w i a)) ∧ B v = y ∧
        ∀ g, B (moved (catalogue x) g) = actOn (wires W G) x g := by
  choose D r e f using h.2.2
  refine ⟨fun w i => D i w,fun i => (r i).poly,funext f,fun g => funext fun i => ?_⟩
  exact ((r i).equiv g).trans (congrArg (g.run (wires W G i)) (e i))

theorem push_limit (h : Follows (wires W G) x y v) (f : Supports c y F)
    (a : ∀ e, Aligned (Q e) (F e))
    (p : ∀ e, Carries (catalogue x) v (tag W e) (J e * L e) (Q e)) :
    Limit (push (both J L) x) (project F y) := by
  obtain ⟨B,hB,b,rb⟩ := replay_state h
  choose C hC l t using p
  let D (w : Values (catalogue x)) : Rect W W := fun e => C e w
  have he : D v = Q := funext l
  have z (e : E) : Aligned (C e v) (F e) := (l e).symm ▸ a e
  let d (w : Values (catalogue x)) := ∏ e, (restrictGate (F e) (C e w)).det
  have hd : PolyFn (coords (catalogue x)) d := PolyFn.prod fun e =>
    PolyFn.det (poly_restriction (hC e) (F e))
  have dn : d v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ =>
    ((isUnit_iff_isUnit_det _).mp (z e).unit).ne_zero
  let Z (w : Values (catalogue x)) := push (moving F (D w)) (B w)
  have hz : Z v = project F y := by unfold Z; rw [he,b,at_target f a]
  have r : ∀ e s, FractionMatrix (coords (catalogue x)) v (fun w => moving F (D w) e s) := by
    intro e s
    cases s
    · exact ((hC e).mul (.const _ (F e))).transpose.fractions v
    exact regular_frame (hC e) (z e)
  rw [← hz]
  refine FractionAt.map (F := Z) (regular_push (D := fun w => moving F (D w)) (u := B) r hB)
    (hd.on_open (S := orbit (catalogue x)) h.1 dn) ?_
  rintro _ ⟨⟨g,rfl⟩,hne⟩
  change d (moved (catalogue x) g) ≠ 0 at hne
  apply mem_zClosure
  change Z (moved (catalogue x) g) ∈ _
  unfold Z
  rw [rb]
  exact on_orbit x g (fun e => t e g) (fun e => (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mp hne e (Finset.mem_univ _))))

end Holant.Layout.Compression

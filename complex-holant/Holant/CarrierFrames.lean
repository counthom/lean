import Holant.PhaseTerminals

/-!
# Fixing compatible coordinates on the lines of a carrier

The public projections and the two physical converters do not
change. Only the coordinates on their one-dimensional ranges do.
-/

open Matrix
noncomputable section
namespace Holant.Tower.Carrier
open Classical Replica Measurement Layout Reversed
variable {Γ : Menu} {k : Subfield ℂ}
    {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [Nonempty I] [DecidableEq I]
    {w : Bundle W} {P : I → Sq W} (d : Carrier k Γ w P)

omit [Nonempty I] [DecidableEq W] [DecidableEq I] in
theorem compressed (i : I) : d.R * P i * d.E = d.Q i := by
  rw [← d.recover,← Matrix.mul_assoc,← Matrix.mul_assoc,d.retract,Matrix.one_mul,
    Matrix.mul_assoc,d.retract,Matrix.mul_one]

variable (L : Cuts W (fun _ : I => Fin 1)) (h : ∀ i, L.E i * L.R i = P i)

def adjust : Cuts d.q.ι (fun _ : I => Fin 1) :=
  ⟨fun i => d.R * L.E i,fun i => L.R i * d.E⟩

omit [Nonempty I] [DecidableEq W] [DecidableEq I] in
include h in
theorem adjusted : CutBasis d.Q (d.adjust L) := by
  have g (i) : (d.adjust L).E i * (d.adjust L).R i = d.Q i := by
    rw [adjust,Matrix.mul_assoc,← Matrix.mul_assoc (L.E i),h,← Matrix.mul_assoc,d.compressed]
  refine ⟨fun i => ?_,g,d.laws.off⟩
  have r := d.resolution.trace_one i
  rw [← g,trace_mul_comm,Matrix.trace,Fintype.sum_unique,diag_apply] at r
  ext a b
  rw [Subsingleton.elim a default,Subsingleton.elim b default,r,one_apply,ite_eq_left rfl]

abbrev reframe (h : ∀ i, L.E i * L.R i = P i) : Carrier k Γ w P :=
  { d with c := d.adjust L, laws := d.adjusted L h }

omit [Nonempty I] [DecidableEq W] [DecidableEq I] in
include h in
theorem crossed (i j : I) :
    (d.E * (d.reframe L h).c.E i) * ((d.reframe L h).c.R j * d.R) = L.E i * L.R j := by
  have t (i) : L.R i * L.E i = 1 := by
    have r : (L.E i * L.R i).trace = 1 := by
      rw [h,← d.recover,trace_mul_comm,← Matrix.mul_assoc,d.retract,Matrix.one_mul,
        d.resolution.trace_one]
    rw [trace_mul_comm,Matrix.trace,Fintype.sum_unique,diag_apply] at r
    ext a b
    rw [Subsingleton.elim a default,Subsingleton.elim b default,r,one_apply,ite_eq_left rfl]
  have e (i) : d.E * (d.R * L.E i) = L.E i := by
    have f : d.E * d.R * P i = P i := by
      rw [← d.recover,Matrix.mul_assoc d.E d.R,← Matrix.mul_assoc d.R,
        ← Matrix.mul_assoc d.R,d.retract,Matrix.one_mul,Matrix.mul_assoc]
    rw [← h,← Matrix.mul_assoc] at f
    have q := congrArg (· * L.E i) f
    rw [Matrix.mul_assoc,Matrix.mul_assoc (L.E i),t,Matrix.mul_one,Matrix.mul_one] at q
    exact (Matrix.mul_assoc _ _ _).symm.trans q
  have r (i) : L.R i * d.E * d.R = L.R i := by
    have f : P i * (d.E * d.R) = P i := by
      rw [← d.recover,Matrix.mul_assoc,← Matrix.mul_assoc d.R,d.retract,Matrix.one_mul]
    rw [← h,Matrix.mul_assoc] at f
    have q := congrArg (L.R i * ·) f
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc (L.R i) (L.E i),t,Matrix.one_mul,
      Matrix.one_mul] at q
    exact (Matrix.mul_assoc _ _ _).trans q
  exact congrArg₂ (· * ·) (e i) (r j)

end Holant.Tower.Carrier

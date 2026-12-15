import Holant.AtomPositions
import Holant.ResidualCircuitNetwork

/-! # The active circuits are restrictions of the common shift -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}
open Equiv Function Residual.Scaling.Words

variable {h : a.Stable n} {t : Valid a.closed y}

def project (p : Spots h t) : (routes h).Name := (routes h).name (incoming p)

theorem project_inj : Injective (project (h := h) (t := t)) := by
  intro p q he
  exact incoming_inj (present_inj (incoming_present p) (incoming_present q) he)

def advanceSpot (p : Spots h t) : Spots h t := (positions h t).symm (outbound p)

theorem inbound_advance (p : Spots h t) : inbound (advanceSpot p) = outbound p :=
  (positions h t).apply_symm_apply _

theorem project_advance (p : Spots h t) :
    project (advanceSpot p) = (routes h).perm (project p) := by
  unfold project
  rw [outgoing_eq (inbound_advance p)]
  exact (step h p.2.val).name h

theorem advance_inj : Injective (advanceSpot (h := h) (t := t)) := by
  intro p q he
  have e := congrArg project he
  rw [project_advance,project_advance] at e
  exact project_inj ((routes h).perm.injective e)

def circuit (h : a.Stable n) (t : Valid a.closed y) : Perm (Spots h t) :=
  Equiv.ofBijective advanceSpot ⟨advance_inj,Finite.surjective_of_injective advance_inj⟩

theorem connection (p : Spots h t) : inbound (circuit h t p) = outbound p :=
  inbound_advance p

theorem follow (p : Spots h t) (m : ℕ) :
    project ((circuit h t ^ m) p) = ((routes h).perm ^ m) (project p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,← ih]
    exact project_advance _

theorem circuit_period (p : Spots h t) :
    minimalPeriod (circuit h t) p = minimalPeriod (routes h).perm (project p) := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro m
  unfold IsPeriodicPt IsFixedPt
  rw [← Perm.coe_pow,← Perm.coe_pow,← follow]
  exact project_inj.eq_iff.symm

def origins (h : a.Stable n) : Finset (routes h).Name := (Starts.exist (routes h).perm).choose

def firstSpots (h : a.Stable n) (t : Valid a.closed y) :=
  Finset.univ.filter (fun p : Spots h t => project p ∈ origins h)

theorem mem_first (p : Spots h t) : p ∈ firstSpots h t ↔ project p ∈ origins h :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem start_once (h : a.Stable n) (t : Valid a.closed y) :
    Starts (circuit h t) (firstSpots h t) := by
  intro p
  have hs : Starts (routes h).perm (origins h) := (Starts.exist _).choose_spec
  obtain ⟨x,⟨hx,m,hm⟩,hu⟩ := hs (project p)
  obtain ⟨q,hq⟩ := (circuit h t ^ m).surjective p
  have he : project q = x := ((routes h).perm ^ m).injective
    ((follow q m).symm.trans ((congrArg project hq).trans hm.symm))
  refine ⟨q,⟨(mem_first q).mpr (he.symm ▸ hx),m,hq⟩,?_⟩
  rintro r ⟨hr,k,hk⟩
  apply project_inj
  exact (hu _ ⟨(mem_first r).mp hr,k,(follow r k).symm.trans (congrArg project hk)⟩).trans he.symm

end Holant.Layout.Network.Analysis

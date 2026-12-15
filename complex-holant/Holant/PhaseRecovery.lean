import Holant.PhaseSchedule

/-!
# Both reductions attached to a single finite schedule

A measured type may occur any number of times, with sectors prescribed
independently. The batch bound is common to all these prescriptions.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {ps rs qs : List Port} {b : ℕ}

namespace Schedule
open Measurement.Closing Residual.Scaling.Words
variable (s : Schedule k Γ v ps rs qs b) {E X : Type}
  [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]

abbrev select (t : E → s.Types) (i : E) := s.measured.get (t i)
abbrev deviceAt (t : E → s.Types) (i : E) : Device k Γ (s.select t i).wire v :=
  s.device (t i)

abbrev SectorsAt (t : E → s.Types) := ∀ i, (s.deviceAt t i).B

def tags (t : E → s.Types) (z : s.SectorsAt t) : E → s.Kind := fun i => ⟨t i,z i⟩

abbrev space (t : E → s.Types) (z : s.SectorsAt t) :=
  Device.SectorAt (s.deviceAt t) z

abbrev Z (t : E → s.Types) (z : s.SectorsAt t) (T : Open (Device.physical (s.select t))) :=
  (Device.restricted (s.deviceAt t) z T).trace

theorem sum_Z (t : E → s.Types) (T : Open (Device.physical (s.select t))) :
    ∑ z, s.Z t z T = T.trace := Device.sum_restricted (s.deviceAt t) T

theorem two_branches (m : ℕ) :
    ∃ B, ∀ {E X : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
      (t : E → s.Types) (z : s.SectorsAt t) (pos neg : E → X),
      (∀ x i, |Batch.profile (s.tags t z) pos neg x i| ≤ (m : ℤ)) →
      ∃ (a : X → Finset X) (σ : Equiv.Perm E) (r : Finset E)
        (ht : ∀ i, s.tags t z (σ i) = s.tags t z i),
        (∀ y, (Finset.univ.filter (fun x => a x = a y)).card ≤ B) ∧
        (∀ i, a (neg (σ i)) = a (pos i)) ∧ Starts σ r ∧ dimensions (s.space t z) r ≠ 0 ∧
        ∀ T : Open (Device.physical (s.select t)),
          (∑ x, Device.firstValue (s.deviceAt t) z T x x) =
            s.Z t z T ^ Fintype.card (J ⊕ J) ∧
          ((∑ x, Device.firstValue (s.deviceAt t) z T x x) ≠ 0 ↔ s.Z t z T ≠ 0) ∧
          (s.Z t z T ≠ 0 → ∃ x, Device.firstValue (s.deviceAt t) z T x x ≠ 0) ∧
          s.Z t z T = (∑ x, Device.matched (s.deviceAt t) z T σ
            (sizes σ (Device.physical s.source) (s.tags t z) ht) x x) / dimensions (s.space t z) r := by
  obtain ⟨B,h⟩ := Device.uniform_value s.chosen s.sector m
  refine ⟨B,?_⟩
  intro E X _ _ _ _ t z pos neg he
  obtain ⟨a,σ,r,ht,hb,hp,hs,hz,f⟩ := h (s.tags t z) pos neg he
  refine ⟨a,σ,r,ht,hb,hp,hs,hz,fun T => ⟨Device.first_power _ _ T,?_,?_,f T⟩⟩
  · simp_rw [Device.first_eq]
    exact Device.same_support _ _ _
  · simp_rw [Device.first_eq]
    exact Device.on_support _ _ _

end Schedule
end Holant.Tower

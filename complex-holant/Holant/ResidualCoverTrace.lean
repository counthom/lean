import Holant.ResidualLiftedCircuits
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Unit traces of circuits after reduction

All steps are invertible matrices over a local ring. The finite residue
field makes each reduced circuit product torsion. Prescribing those
orders in a further cover makes the trace a unit on every lifted return.
-/

namespace Holant.Residual.Cover
open Classical Matrix Equiv IsLocalRing
noncomputable section

variable {O : Type} [CommRing O] [IsLocalRing O] {r : ℕ}

abbrev GL (O : Type) [CommRing O] (r : ℕ) := (Matrix (Fin r) (Fin r) O)ˣ

def reduce (O : Type) [CommRing O] [IsLocalRing O] (r : ℕ) :
    GL O r →* GL (ResidueField O) r :=
  Units.map (residue O).mapMatrix.toMonoidHom

theorem unit_trace {M : GL O r} (h : reduce O r M = 1)
    (hr : (r : ResidueField O) ≠ 0) : IsUnit M.val.trace := by
  have he : (residue O).mapMatrix M.val = 1 := congrArg Units.val h
  have hm : residue O M.val.trace = ((residue O).mapMatrix M.val).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum]
  rw [← residue_ne_zero_iff_isUnit, hm, he, trace_one, Fintype.card_fin]
  exact hr

theorem small_dim (p : ℕ) [CharP (ResidueField O) p] (hp : 0 < r) (hr : r < p) :
    (r : ResidueField O) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff _ p]
  exact fun h => (Nat.not_le_of_lt hr) (Nat.le_of_dvd hp h)

namespace Circuits

variable {A D X : Type} {d : Directions A} (c : Circuits d D) (dim : D → ℕ)
  (M : ∀ u, D → GL O (dim u))

def transport (u : D) (m : ℕ) := read (M u) (segment (c.dart u) m)
def circuitTrace (u : D) (m : ℕ) := (c.transport dim M u m).val.trace

def TraceUnits (ρ : A → Perm X) :=
  ∀ (u : D) (x : X) (m : ℕ), (c.lift ρ ^ m) (u, x) = (u, x) →
    IsUnit (c.circuitTrace dim M u m)

variable [Fintype A] [Fintype D]

theorem trace_units_of_torsion (hr : ∀ u, (dim u : ResidueField O) ≠ 0)
    (ht : ∀ u, IsOfFinOrder (reduce O _ (c.transport dim M u (c.lap u)))) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (ρ : A → Perm X),
      (∀ a, ρ (d.rev a) = (ρ a)⁻¹) ∧ c.TraceUnits dim M ρ := by
  let τ (u : D) (v : D) := reduce O _ (M u v)
  have he (u) (m) : read (τ u) (segment (c.dart u) m) = reduce O _ (c.transport dim M u m) :=
    read_hom _ _ _
  obtain ⟨X, hX, hn, ρ, hrev, hρ⟩ := c.trivial_returns τ (fun u => by rw [he]; exact ht u)
  refine ⟨X, hX, hn, ρ, hrev, fun u x m hm => ?_⟩
  apply unit_trace _ (hr u)
  rw [← he]
  exact hρ u x m hm

theorem trace_units [Finite (ResidueField O)] (p : ℕ) [CharP (ResidueField O) p]
    (hp : ∀ u, 0 < dim u) (hr : ∀ u, dim u < p) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (ρ : A → Perm X),
      (∀ a, ρ (d.rev a) = (ρ a)⁻¹) ∧ c.TraceUnits dim M ρ :=
  c.trace_units_of_torsion dim M (fun u => small_dim p (hp u) (hr u))
    (fun _ => isOfFinOrder_of_finite _)

end Circuits
end
end Holant.Residual.Cover

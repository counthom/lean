import Holant.InvariantWiring
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The product group and its invariant integral

We use the Borel measure on the product topology. Each finite list
and every fixed polynomial in it uses only finitely many coordinates.
-/

open Matrix MeasureTheory
noncomputable section
namespace Holant.Replica
open Classical

section
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

theorem unitary_compact : CompactSpace (unitary (Sq A)) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Sq A) 1).of_isClosed_subset
  · have h₁ : IsClosed {U : Sq A | star U * U = 1} :=
      isClosed_eq (continuous_id.star.mul continuous_id) continuous_const
    have h₂ : IsClosed {U : Sq A | U * star U = 1} :=
      isClosed_eq (continuous_id.mul continuous_id.star) continuous_const
    exact h₁.inter h₂
  · intro U hU
    rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary hU]

omit [Nonempty A] in
theorem unitary_topological : IsTopologicalGroup (unitary (Sq A)) where
  continuous_inv := continuous_subtype_val.star.subtype_mk _

end

instance compactU : CompactSpace GroupU := by
  let : ∀ s : Site, CompactSpace (unitary (Sq s.ι)) := fun _ => unitary_compact
  unfold GroupU
  infer_instance

instance topologicalU : IsTopologicalGroup GroupU := by
  let : ∀ s : Site, IsTopologicalGroup (unitary (Sq s.ι)) := fun _ => unitary_topological
  unfold GroupU
  infer_instance

theorem rho_continuous {A : Type} (a : Bundle A) (i j : A) :
    Continuous (fun g => rho g a i j) := by
  induction a with
  | empty => exact continuous_const
  | @atom I n s _ _ =>
    have h : Continuous (fun g : GroupU => matrices g ⟨I,n⟩ i j) :=
      (continuous_apply (A := fun s : Site => unitary (Sq s.ι)) ⟨I,n⟩).subtype_val.matrix_elem i j
    cases s
    · exact h.star
    · exact h
  | pair a b ha hb =>
    exact (ha i.1 j.1).mul (hb i.2 j.2)

section Integral

scoped instance measurableU : MeasurableSpace GroupU := borel GroupU
scoped instance borelU : BorelSpace GroupU := ⟨rfl⟩

def avg (f : GroupU → ℂ) : ℂ := ∫ g, f g ∂Measure.haar

theorem integrable {f : GroupU → ℂ} (h : Continuous f) : Integrable f Measure.haar :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem avg_left (f : GroupU → ℂ) (u : GroupU) : avg (fun g => f (u*g)) = avg f :=
  integral_mul_left_eq_self f u

theorem avg_add {f h : GroupU → ℂ} (hf : Continuous f) (hh : Continuous h) :
    avg (fun g => f g + h g) = avg f + avg h :=
  integral_add (integrable hf) (integrable hh)

theorem avg_mul (f : GroupU → ℂ) (z : ℂ) : avg (fun g => z * f g) = z * avg f :=
  integral_const_mul z f

theorem avg_mul' (f : GroupU → ℂ) (z : ℂ) : avg (fun g => f g * z) = avg f * z :=
  integral_mul_const z f

theorem avg_sum {I : Type*} [Fintype I] (f : I → GroupU → ℂ) (h : ∀ i, Continuous (f i)) :
    avg (fun g => ∑ i, f i g) = ∑ i, avg (f i) :=
  integral_finsetSum _ (fun i _ => integrable (h i))

end Integral
end Holant.Replica

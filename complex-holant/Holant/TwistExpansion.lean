import Holant.TwistBasis

/-!
# Twisted conjugation spans the commutant

The index permutation preserves the commutator pairing. It need not
act transitively, and the coordinate dimensions can be unequal.
-/

open Matrix
noncomputable section
namespace Holant.Measurement.RaySystem
open Classical
variable {G D : Type} [CommGroup G] [Fintype G] [Fintype D] [DecidableEq D]
  (P : RaySystem G D) [Nonempty D]

theorem difference_expansion (f : Equiv.Perm G)
    (iso : ∀ x y, P.omega (f x) (f y) = P.omega x y)
    (A : Sq D) (h : ∀ x, f x = x → Commute (P.U x).val A) :
    ∃ c : G → ℂ, ∑ g, c g • ((P.U g).val * ((P.U (f g))⁻¹).val) = A := by
  let V := fun g => (P.U g).val * ((P.U (f g))⁻¹).val
  apply (Submodule.mem_span_range_iff_exists_fun ℂ (v := V)).mp
  have b : A ∈ Submodule.span ℂ (Set.range fun g => (P.U g).val) := by
    rw [P.spans]; trivial
  obtain ⟨a,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp b
  rw [← e]
  apply Submodule.sum_mem
  intro y _
  by_cases n : a y = 0
  · rw [n,zero_smul]; exact Submodule.zero_mem _
  apply Submodule.smul_mem
  obtain ⟨g,rfl⟩ := P.pairing.difference f (fun x z => congrArg Units.val (iso x z))
    (fun x l => P.coefficients e (h x l) y n)
  have w : V g ∈ Submodule.span ℂ (Set.range V) := Submodule.subset_span (Set.mem_range_self g)
  rw [show V g = (P.U g).val * ((P.U (f g))⁻¹).val from rfl,← Units.val_mul,
    P.inv_product,scale_val_mul] at w
  exact (Submodule.smul_mem_iff _ (Units.ne_zero _)).mp w

theorem inserted_expansion (f : Equiv.Perm G) (r : G → G)
    (iso : ∀ x y, P.omega (f x) (f y) = P.omega x y)
    (T : RayMatrix D) (tw : ∀ x, P.U (f x) * T = T * P.U (r x))
    (A : Sq D) (h : ∀ x, f x = x → r x = x ∧ Commute (P.U x).val A) :
    ∃ c : G → ℂ, ∑ g, c g • ((P.U g).val * T.val * ((P.U (r g))⁻¹).val) = A := by
  have b (x) (l : f x = x) : Commute (P.U x).val (T⁻¹).val := by
    have e := tw x
    rw [l,(h x l).1] at e
    have w : Commute (P.U x) T := e
    exact congrArg Units.val w.inv_right.eq
  obtain ⟨c,e⟩ := P.difference_expansion f iso (A * (T⁻¹).val)
    (fun x l => (h x l).2.mul_right (b x l))
  have p (g) : (P.U (f g))⁻¹ * T = T * (P.U (r g))⁻¹ := by
    apply mul_right_cancel (b := P.U (r g))
    rw [mul_assoc,← tw,inv_mul_cancel_left,inv_mul_cancel_right]
  refine ⟨c,?_⟩
  have v := congrArg (· * T.val) e
  rw [Matrix.sum_mul,Matrix.mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,
    Matrix.mul_one] at v
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) v
  rw [Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Units.val_mul ((P.U (f g))⁻¹) T,p]
  rfl

end Holant.Measurement.RaySystem

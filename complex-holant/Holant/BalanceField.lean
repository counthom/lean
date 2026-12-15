import Holant.Moments
import Holant.OrbitField
import Holant.StarSpecialize

/-!
# Descent of all signed balance equations

Only observables over the coefficient field need to be tested. For
these the equations specialize as polynomial identities in a tuple and
its conjugate.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {k : Subfield ℂ} {Γ : Menu} {A : Type}

theorem localSum_over {M : ArrayM} (hm : ∀ s, Over k (M s)) (a : Bundle A) :
    Over k (localSum M a) := by
  induction a with
  | empty => exact fun _ _ => k.zero_mem
  | @atom I n s _ _ =>
    cases s
    · exact fun i j => k.neg_mem (hm ⟨I,n⟩ j i)
    · exact hm ⟨I,n⟩
  | pair a b ha hb =>
    intro i j
    rw [localSum,Matrix.add_apply,kroneckerMap_apply,kroneckerMap_apply]
    exact k.add_mem (k.mul_mem (ha _ _) (Over.one _ _)) (k.mul_mem (Over.one _ _) (hb _ _))

variable (L : ℂ →ₗ[k] ℂ)

theorem scalar_left {z : ℂ} (hz : z ∈ k) (v : ℂ) : L (z * v) = z * L v :=
  L.map_smul (⟨z,hz⟩ : k) v

theorem scalar_right {z : ℂ} (hz : z ∈ k) (v : ℂ) : L (v * z) = L v * z := by
  rw [mul_comm,scalar_left L hz,mul_comm]

def down (M : ArrayM) : ArrayM := fun s => (M s).map L

theorem down_localSum (M : ArrayM) (a : Bundle A) (i j : A) :
    localSum (down L M) a i j = L (localSum M a i j) := by
  induction a with
  | empty => exact (map_zero L).symm
  | @atom I n s _ _ =>
    cases s
    · exact (map_neg L (M ⟨I,n⟩ j i)).symm
    · rfl
  | pair a b ha hb =>
    simp only [localSum,Matrix.add_apply,kroneckerMap_apply,map_add,ha,hb,
      scalar_left L (Over.one _ _),scalar_right L (Over.one _ _)]

theorem down_total [ConjField k] (hg : Γ.over k) (M : ArrayM) :
    total Γ (down L M) = L (total Γ M) := by
  rw [total_get,total_get,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hg _ (List.get_mem Γ i)
  simp only [moment,dotProduct,mulVec,Pi.star_apply,down_localSum,map_sum,
    scalar_left L (ConjField.closed (h _)),scalar_right L (h _)]

theorem balanced_over [ConjField k] (hg : Γ.over k)
    (h : ∀ M : ArrayM, (∀ s, Over k (M s)) → total Γ M = 0) : BalancedList Γ := by
  apply balanced_iff.mpr
  intro M
  by_contra hn
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show total Γ M ∉ (⊥ : Submodule k ℂ) from hn)
  let L : ℂ →ₗ[k] ℂ := (Algebra.linearMap k ℂ).comp f
  have he := h (down L M) (fun s i j => (f (M s i j)).property)
  rw [down_total _ hg] at he
  exact hf (Subtype.ext he)

theorem BalancedList.specialize [ConjField k] {v w : Values Γ}
    {J : Type} {z : J → ℂ} {s : Specialization k z}
    (h : BalancedList (changed Γ v)) (hw : (changed Γ w).over k)
    (hr : ∀ i j, s.Rel (v i j) (w i j) ∧ s.Rel (Star.star (v i j)) (Star.star (w i j))) :
    BalancedList (changed Γ w) := by
  apply balanced_over hw
  intro M hm
  have he : s.Rel (total (changed Γ v) M) (total (changed Γ w) M) := by
    rw [total_changed,total_changed]
    apply Specialization.sum
    intro i
    apply Specialization.sum
    intro j
    exact (hr i j).2.mul (Specialization.sum fun l =>
      (s.constant (localSum_over hm _ j l)).mul (hr i l).1)
  rw [h.total_zero] at he
  exact he.constant_eq k.zero_mem

end Holant.Replica

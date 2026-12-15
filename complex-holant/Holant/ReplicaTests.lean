import Holant.Readings

/-!
# Product tests suffice for balance

Matrix units on a grouped type are products of ordinary matrix units.
The observable outside the used types is immaterial.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ : Menu} {m : ℕ}

def spot (s : Site) (M : Sq s.ι) : ArrayM :=
  fun t => if h : s = t then h ▸ M else 0

@[simp] theorem spot_self (s : Site) (M : Sq s.ι) : spot s M s = M := by simp [spot]
theorem spot_other {s t : Site} (h : s ≠ t) (M : Sq s.ι) : spot s M t = 0 := by
  simp [spot,h]

theorem single_sheets {A : Type} [DecidableEq (Fin m → A)] (i j x y : Fin m → A) :
    (single i j (1 : ℂ)) x y = ∏ t, single (i t) (j t) (1 : ℂ) (x t) (y t) := by
  by_cases h : i = x ∧ j = y
  · simp [h.1,h.2]
  rw [single_apply,ite_eq_right h]
  have hn : ¬ ∀ t, i t = x t ∧ j t = y t :=
    fun ht => h ⟨funext (fun t => (ht t).1),funext (fun t => (ht t).2)⟩
  obtain ⟨t,ht⟩ := not_forall.mp hn
  symm
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  exact (single_apply _ _ _ _ _).trans (ite_eq_right ht)

theorem product_unit (hm : 0 < m) (s : Site) (hs : s ∈ sites Γ) (i j : Fin m → s.ι) :
    ProductTest Γ (fun t => spot s (single (i t) (j t) 1))
      (spot (groupedSite Γ m s) (single i j 1)) := by
  intro r hr x y
  by_cases he : s = r
  · subst r
    simp only [spot_self]
    exact @single_sheets m s.ι (Classical.typeDecidableEq _) i j x y
  have hn : groupedSite Γ m s ≠ groupedSite Γ m r :=
    fun e => he (color_inj hs hr (congrArg Site.name e))
  simp only [spot_other hn,spot_other he,Matrix.zero_apply]
  exact (Finset.prod_eq_zero (Finset.mem_univ (⟨0,hm⟩ : Fin m)) rfl).symm

def observable (Γ : Menu) : ArrayM →ₗ[ℂ] ℂ where
  toFun := total Γ
  map_add' M N := by simpa using total_add Γ M N 1
  map_smul' c M := by
    have h : total Γ 0 = 0 := by
      have hh := total_add Γ 0 0 1
      simpa using hh.symm
    simpa [h] using total_add Γ 0 M c

theorem spot_matrix (s : Site) (M : Sq s.ι) :
    spot s M = ∑ i, ∑ j, M i j • spot s (single i j 1) := by
  funext t
  by_cases ht : s = t
  · subst t
    ext x y
    simp [Finset.sum_apply,Matrix.sum_apply,single_apply,ite_and]
  simp [Finset.sum_apply,spot_other ht]

theorem product_suffices (hm : 0 < m)
    (h : ∀ (M : Fin m → ArrayM) (N : ArrayM), ProductTest Γ M N →
      total (grouped Γ m) N = 0) : BalancedList (grouped Γ m) := by
  apply balanced_iff.mpr
  intro N
  let L := observable (grouped Γ m)
  let F (s : ↥(sites Γ)) :=
    spot (groupedSite Γ m s.val) (N (groupedSite Γ m s.val))
  have hs (s : ↥(sites Γ)) : L (F s) = 0 := by
    rw [show F s = _ from spot_matrix _ _,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul,show L _ = 0 from h _ _ (product_unit hm s.val s.property i j),smul_zero]
  let R := N - ∑ s, F s
  have hr : ProductTest Γ (fun _ : Fin m => 0) R := by
    intro s h' i j
    have he : R (groupedSite Γ m s) = 0 := by
      unfold R
      rw [Pi.sub_apply,Finset.sum_apply,Fintype.sum_eq_single ⟨s,h'⟩]
      · simp [F]
      intro t ht
      apply spot_other
      exact fun e => ht (Subtype.ext (color_inj t.property h' (congrArg Site.name e)))
    rw [he]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,hm⟩ : Fin m)) rfl
  have he : L (N - ∑ s, F s) = 0 := h _ _ hr
  rwa [map_sub,map_sum,Finset.sum_eq_zero (fun s _ => hs s),sub_zero] at he

end Holant.Replica

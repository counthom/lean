import Holant.ListAction

/-!
# Adjoint stability of the linear span from a small-angle estimate

All components of the argument concern one simultaneous tuple. A
functional separating a reversed conjugate from the open diagram span
would vanish on every polynomial moment and be nonzero at the peak.
-/

open Matrix Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace Holant.Replica
open Classical

variable {A : Type} [Fintype A] {a : Bundle A} {Γ : Menu} {k : Subfield ℂ}

def Narrow (Γ : Menu) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝 (1 : GroupU), |(overlap Γ g).im| ≤ ε * deficit Γ g

theorem near_compact {P : GroupU → Prop}
    (h : ∀ u, tuple Γ u = tuple Γ 1 → ∀ᶠ g in 𝓝 u, P g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g, deficit Γ g < δ → P g := by
  let S := (interior {g | P g})ᶜ
  have hc : IsCompact S := isOpen_interior.isClosed_compl.isCompact
  have hd : Continuous (deficit Γ) :=
    continuous_const.sub (Complex.continuous_re.comp (overlap_continuous Γ))
  rcases Set.eq_empty_or_nonempty S with hs|hs
  · refine ⟨1,one_pos,fun g _ => ?_⟩
    apply interior_subset (s := {g | P g})
    exact of_not_not fun hn => Set.notMem_empty g (hs ▸ (show g ∈ S from hn))
  obtain ⟨g,hg,hmin⟩ := hc.exists_isMinOn hs hd.continuousOn
  have hn : deficit Γ g ≠ 0 := by
    intro he
    exact hg (mem_interior_iff_mem_nhds.mpr (h g ((deficit_zero _ _).mp he)))
  refine ⟨_,lt_of_le_of_ne (deficit_nonneg _ _) hn.symm,fun u hu => ?_⟩
  apply interior_subset (s := {g | P g})
  exact of_not_not fun h' => hu.not_ge (hmin (show u ∈ S from h'))

theorem Narrow.aligned (ha : Narrow Γ) {h : GroupU → ℂ} (hh : Continuous h)
    (ht : ∀ u, tuple Γ u = tuple Γ 1 → h u = 1) :
    Aligned (overlap Γ) h (radius Γ) := by
  intro ε hε
  apply near_compact (Γ := Γ) (P := fun g =>
    |(overlap Γ g).im| ≤ ε * deficit Γ g ∧ ‖h g - 1‖ ≤ ε)
  intro u hu
  have he (g : GroupU) : overlap Γ (u⁻¹*g) = overlap Γ g := by rw [← tuple_move,hu]; rfl
  have hl : Tendsto (fun g => u⁻¹*g) (𝓝 u) (𝓝 1) := by
    simpa using (continuous_const.mul continuous_id).tendsto u (f := fun g : GroupU => u⁻¹*g)
  have hc : ContinuousAt (fun g => ‖h g - 1‖) u := (hh.sub continuous_const).norm.continuousAt
  have hv : ‖h u - 1‖ < ε := by simpa [ht u hu]
  filter_upwards [hl.eventually (ha ε hε),hc.eventually (gt_mem_nhds hv)] with g h₁ h₂
  exact ⟨by simpa only [deficit,he] using h₁,le_of_lt h₂⟩

theorem expand_form (L : (A → ℂ) →ₗ[ℂ] ℂ) (x : A → ℂ) :
    L x = ∑ i, x i * L (Pi.basisFun ℂ A i) := by
  simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] using
    (congrArg L ((Pi.basisFun ℂ A).sum_repr x)).symm

theorem form_moments (L : (A → ℂ) →ₗ[ℂ] ℂ) {f : GroupU → A → ℂ}
    (hm : Motion Γ a f) (hl : Space k Γ a ≤ LinearMap.ker L) :
    NullMoments (overlap Γ) (fun g => L (f g)) := by
  intro n
  have he := LinearMap.mem_ker.mp (hl (overlap_power k Γ n hm))
  rw [expand_form] at he
  refine Eq.trans ?_ he
  let b := Pi.basisFun ℂ A
  let w (i : A) (g : GroupU) := f g i * overlap Γ g ^ n * L (b i)
  have hc (i) : Continuous (w i) :=
    ((hm.cont i).mul ((overlap_continuous Γ).pow n)).mul continuous_const
  have hu : (fun g => L (f g) * overlap Γ g ^ n) = fun g => ∑ i, w i g := by
    funext g
    rw [expand_form,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  rw [hu,avg_sum _ hc]
  simp only [w,b,avg_mul']

theorem Narrow.recover (ha : Narrow Γ) {f : GroupU → A → ℂ} (hm : Motion Γ a f)
    (ht : ∀ u, tuple Γ u = tuple Γ 1 → f u = f 1) :
    f 1 ∈ Space k Γ a := by
  by_contra hn
  obtain ⟨L,hl,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  let M := (L (f 1))⁻¹ • L
  have hc : Continuous (fun g => M (f g)) :=
    M.continuous_of_finiteDimensional.comp (continuous_pi hm.cont)
  have he (u) (h : tuple Γ u = tuple Γ 1) : M (f u) = 1 := by
    simp [M,ht u h,hl]
  apply (ha.aligned hc he).detect (tuple_cover Γ) (overlap_continuous Γ) hc (overlap_le Γ)
  apply form_moments M hm (k := k)
  intro x hx
  simp [M,LinearMap.mem_ker.mp (hk hx)]

theorem Narrow.named (ha : Narrow Γ) (k : Subfield ℂ) (t : Table) (ht : t ∈ Γ) :
    (fun i => star (t.val i)) ∈ Space k Γ t.slots.dual := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
  have hd : Live Γ (Γ.get j).slots :=
    Live.named (a := (Γ.get j).slots) (x := (Γ.get j).val) ht
  have hm := (hd.drive (Γ.get j).val).dual
  have he (u) (h : tuple Γ u = tuple Γ 1) :
      drive (Γ.get j).slots (Γ.get j).val u = drive (Γ.get j).slots (Γ.get j).val 1 :=
    funext fun i => congrArg (fun z : EuclideanSpace ℂ (Positions Γ) => z ⟨j,i⟩) h
  simpa only [drive_one] using (ha.recover (k := k) hm (fun u h => by rw [he u h]))

end Holant.Replica

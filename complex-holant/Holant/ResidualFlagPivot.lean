import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# A common basis for two weighted flags

Choose the smallest available row weight and then the largest column
weight in the support of that row. The elementary pivot operations
respect both weight orders and leave earlier pivots untouched. In the
resulting monomial matrix, the permutation identifies the two labellings
of the common basis.
-/

namespace Holant.Residual.Flags
open Matrix Classical Finset
noncomputable section

variable {K I : Type} [Field K]

def Respects (x y : I → ℝ) (A : Matrix I I K) : Prop :=
  ∀ i j, A i j ≠ 0 → x j ≤ y i

namespace Respects
variable {x y z : I → ℝ} {A B : Matrix I I K}

theorem one [DecidableEq I] (x : I → ℝ) : Respects x x (1 : Matrix I I K) := by
  intro i j h
  by_cases he : i = j
  · exact le_of_eq (congrArg x he.symm)
  · exact (h (one_apply_ne he)).elim

theorem mul [Fintype I] (h : Respects x y A) (g : Respects y z B) : Respects x z (B*A) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  exact (h k j (right_ne_zero_of_mul hk)).trans (g i k (left_ne_zero_of_mul hk))

theorem add (h : Respects x y A) (g : Respects x y B) : Respects x y (A+B) := by
  intro i j hij
  by_cases ha : A i j = 0
  · exact g i j (by simpa only [Matrix.add_apply,ha,zero_add] using hij)
  · exact h i j ha

theorem smul (h : Respects x y A) (c : K) : Respects x y (c • A) :=
  fun i j he => h i j (right_ne_zero_of_mul he)

theorem sub (h : Respects x y A) (g : Respects x y B) : Respects x y (A-B) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using h.add (g.smul (-1))

end Respects

variable [Fintype I] [DecidableEq I]

abbrev GL (I K : Type) [Field K] [Fintype I] [DecidableEq I] := (Matrix I I K)ˣ

def Preserves (x : I → ℝ) (A : GL I K) := Respects x x A.val ∧ Respects x x A.inv

namespace Preserves
variable {x : I → ℝ} {A B : GL I K}

theorem one (x : I → ℝ) : Preserves x (1 : GL I K) := ⟨Respects.one _, Respects.one _⟩

theorem mul (h : Preserves x A) (g : Preserves x B) : Preserves x (A*B) :=
  ⟨g.1.mul h.1,h.2.mul g.2⟩

theorem inv (h : Preserves x A) : Preserves x A⁻¹ := ⟨h.2,h.1⟩

end Preserves

namespace Pivot

def row (i : I) (c : I → K) : Matrix I I K :=
  1 + Matrix.of fun u v => if v = i then c u else 0

theorem row_mul (i : I) (c : I → K) (A : Matrix I I K) (u v) :
    (row i c * A) u v = A u v + c u * A i v := by
  rw [row, Matrix.add_mul,Matrix.one_mul]
  simp [Matrix.mul_apply]

theorem row_inv (i : I) (c : I → K) (hc : c i = 0) : row i c * row i (-c) = 1 := by
  ext u v
  rw [row_mul]
  by_cases h : v = i
  · subst v
    simp [row,hc]
  · simp [row,h,Ne.symm h]

def left (i : I) (c : I → K) (hc : c i = 0) : GL I K :=
  ⟨row i c,row i (-c), row_inv _ _ hc, by
    simpa only [neg_neg] using row_inv i (-c) (by simp [hc])⟩

def right (j : I) (c : I → K) (hc : c j = 0) : GL I K :=
  ⟨(left j c hc).valᵀ,(left j c hc).invᵀ,by rw [← transpose_mul,Units.inv_val,transpose_one],
    by rw [← transpose_mul,Units.val_inv,transpose_one]⟩

theorem mul_right (j : I) (c : I → K) (hc : c j = 0) (A : Matrix I I K) (u v) :
    (A * (right j c hc).val) u v = A u v + c v * A u j := by
  have he := row_mul j c Aᵀ v u
  rw [← Matrix.transpose_transpose (A * _),transpose_mul]
  change ((row j c)ᵀᵀ * Aᵀ) v u = _
  rw [transpose_transpose,he]
  rfl

omit [Fintype I] in
theorem row_respects (x : I → ℝ) (i : I) (c : I → K) (h : ∀ u, c u ≠ 0 → x i ≤ x u) :
    Respects x x (row i c) := by
  apply (Respects.one x).add
  intro u v he
  by_cases hv : v = i
  · subst v
    exact h u (by simpa using he)
  · exact (he (by simp [hv])).elim

omit [Fintype I] in
theorem column_respects (x : I → ℝ) (i : I) (c : I → K) (h : ∀ u, c u ≠ 0 → x u ≤ x i) :
    Respects x x (row i c)ᵀ := by
  rw [row,transpose_add,transpose_one]
  apply (Respects.one x).add
  intro u v he
  by_cases hu : u = i
  · subst u
    exact h v (by simpa using he)
  · exact (he (by simp [hu])).elim

structure Isolated (A : Matrix I I K) (i j : I) : Prop where
  live : A i j ≠ 0
  offRow : ∀ v, v ≠ j → A i v = 0
  offCol : ∀ u, u ≠ i → A u j = 0

def Outside (A : Matrix I I K) (s : Finset I) := ∀ u ∉ s, ∃ v, Isolated A u v

variable {A : GL I K} {s : Finset I} {i j : I}

theorem exists_column (A : GL I K) (i : I) : ∃ j, A.val i j ≠ 0 := by
  have hh : (A.val * A.inv) i i ≠ 0 := by rw [A.val_inv,one_apply_eq]; exact one_ne_zero
  rw [Matrix.mul_apply] at hh
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  exact ⟨j,left_ne_zero_of_mul hj⟩

theorem step (h : Outside A.val s) (hi : i ∈ s) (hj : A.val i j ≠ 0)
    (x : I → ℝ) (hmin : ∀ u ∈ s, x i ≤ x u) (hmax : ∀ v, A.val i v ≠ 0 → x v ≤ x j) :
    ∃ L R : GL I K, Preserves x L ∧ Preserves x R ∧
      Outside (L * A * R).val (s.erase i) := by
  let c (u : I) := if u = i then 0 else -(A.val u j / A.val i j)
  let d (v : I) := if v = j then 0 else -(A.val i v / A.val i j)
  have hc : c i = 0 := by simp [c]
  have hd : d j = 0 := by simp [d]
  have hcx (u) (hu : c u ≠ 0) : x i ≤ x u := by
    apply hmin
    by_contra hn
    obtain ⟨v,hv⟩ := h u hn
    have hu' : u ≠ i := fun he => hn (he.symm ▸ hi)
    have hv' : j ≠ v := by
      intro he
      exact hj (he.symm ▸ hv.offCol i hu'.symm)
    exact hu (by simp [c,hv.offRow j hv'])
  have hdx (v) (hv : d v ≠ 0) : x v ≤ x j :=
    hmax v (fun he => hv (by simp [d,he]))
  let L := left i c hc
  let R := right j d hd
  refine ⟨L,R,⟨row_respects _ _ _ hcx,row_respects x i (-c)
    (fun u hu => hcx u (by simpa using hu))⟩,
    ⟨column_respects _ _ _ hdx,column_respects x j (-d)
    (fun v hv => hdx v (by simpa using hv))⟩,?_⟩
  have hcol (u) (hu : u ≠ i) : (L.val * A.val) u j = 0 := by
    rw [show L.val = row i c from rfl,row_mul,show c u = _ from ite_eq_right hu,
      neg_mul,div_mul_cancel₀ _ hj,add_neg_cancel]
  have hr (v) : (L.val * A.val) i v = A.val i v := by
    rw [show L.val = row i c from rfl,row_mul,hc,zero_mul,add_zero]
  have he (u v) : (L * A * R).val u v =
      (L.val * A.val) u v + d v * (L.val * A.val) u j := mul_right _ _ _ _ _ _
  intro u hu
  by_cases hui : u = i
  · subst u
    refine ⟨j,?_,?_,?_⟩
    · rwa [he,hr,hd,zero_mul,add_zero]
    · intro v hv
      rw [he,hr,hr,show d v = _ from ite_eq_right hv,neg_mul,
        div_mul_cancel₀ _ hj,add_neg_cancel]
    · intro a ha
      rw [he,hcol a ha,mul_zero,add_zero]
  · have hn : u ∉ s := fun hs => hu (Finset.mem_erase.mpr ⟨hui,hs⟩)
    obtain ⟨v,hv⟩ := h u hn
    have hvj : j ≠ v := by
      intro he
      exact hj (he.symm ▸ hv.offCol i (Ne.symm hui))
    have hu0 : c u = 0 := by simp [c,hv.offRow _ hvj]
    have hv0 : d v = 0 := by simp [d,hv.offCol _ (Ne.symm hui)]
    have hrow (b) : (L * A * R).val u b = A.val u b := by
      rw [he,hcol u hui,mul_zero,add_zero,show L.val = row i c from rfl,row_mul,
        hu0,zero_mul,add_zero]
    refine ⟨v,by rw [hrow]; exact hv.live,fun b hb => by rw [hrow,hv.offRow b hb],?_⟩
    intro a ha
    rw [he,hv0,zero_mul,add_zero,show L.val = row i c from rfl,row_mul,
      hv.offCol a ha,hv.offCol i (Ne.symm hui),mul_zero,add_zero]

theorem eliminate (x : I → ℝ) (s : Finset I) (A : GL I K) (h : Outside A.val s) :
    ∃ L R : GL I K, Preserves x L ∧ Preserves x R ∧ Outside (L * A * R).val ∅ := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨1,1,Preserves.one _,Preserves.one _,by simpa only [one_mul,mul_one] using h⟩
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image _ x hs
    let C := Finset.univ.filter fun j => A.val i j ≠ 0
    have hc : C.Nonempty := by
      obtain ⟨j,hj⟩ := exists_column A i
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ x hc
    obtain ⟨L,R,hl,hr,he⟩ := step h hi (mem_filter.mp hj).2 x hmin
      (fun v hv => hmax v (mem_filter.mpr ⟨mem_univ _,hv⟩))
    obtain ⟨L',R',hl',hr',he'⟩ := ih _ (Finset.erase_ssubset hi) _ he
    exact ⟨L' * L, R * R',hl'.mul hl,hr.mul hr',by simpa only [mul_assoc] using he'⟩

/-- Two bases carrying the same list of weights admit a common
splitting. The second list is reindexed by a permutation. -/
theorem common (x : I → ℝ) (A : GL I K) :
    ∃ (L : GL I K) (σ : Equiv.Perm I),
      Preserves x L ∧ Respects x (x ∘ σ) (L*A).val := by
  obtain ⟨L,R,hl,hr,he⟩ := eliminate x univ A (by simp [Outside])
  choose f hf using fun i => he i (notMem_empty _)
  have hi : Function.Injective f := by
    intro i j hij
    by_contra hn
    exact (hf i).live (hij.symm ▸ (hf j).offCol i hn)
  let σ : Equiv.Perm I := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  have hh : Respects x (x ∘ σ) (L*A*R).val := by
    intro i j hij
    by_cases h : j = f i
    · subst j; exact le_rfl
    · exact (hij ((hf i).offRow j h)).elim
  refine ⟨L,σ,hl,?_⟩
  have ht := hr.2.mul hh
  rw [Units.val_mul,Matrix.mul_assoc,R.val_inv,Matrix.mul_one] at ht
  exact ht

end Pivot
end
end Holant.Residual.Flags

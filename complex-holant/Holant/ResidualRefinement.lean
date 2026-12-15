import Holant.ResidualRoutes

/-!
# Stabilization of the one-sided decompositions

Every part has dimension at least two. Extending a path splits the
corresponding part as a tensor product and retains the path prefix.
A qualitative bound follows without a recurrence. For a recurrence
with persistent simultaneous equality the bound is effective as well.
-/

namespace Holant.Residual
open Classical Function
noncomputable section

/-- The roots include both the incidence and the starting sector. -/
structure HalfTrees (I E : Type) where
  dim : I → ℕ
  F : I → ℕ → Type
  finite : ∀ i n, Fintype (F i n)
  size : ∀ i n, F i n → ℕ
  large : ∀ i n x, 2 ≤ size i n x
  total : ∀ i n, (∏ x, size i n x) = dim i
  truncate : ∀ i n, F i (n + 1) → F i n
  split : ∀ i n x, (∏ y ∈ Finset.univ.filter (fun y => truncate i n y = x), size i (n + 1) y) =
    size i n x
  label : ∀ i n, F i n → Fin n → E
  separate : ∀ i n, Injective (label i n)
  keeps : ∀ i n y k, label i (n + 1) y (Fin.castSucc k) = label i n (truncate i n y) k

attribute [instance] HalfTrees.finite

namespace HalfTrees
variable {I E : Type} (t : HalfTrees I E)

theorem covered (i : I) (n : ℕ) : Surjective (t.truncate i n) := by
  intro x
  by_contra! h
  have he : Finset.univ.filter (fun y => t.truncate i n y = x) = ∅ := by
    ext y; simp [h y]
  have hs := t.split i n x
  rw [he, Finset.prod_empty] at hs
  have := t.large i n x
  omega

def fixed (n : ℕ) := ∀ i, Bijective (t.truncate i n)

theorem same_size {n : ℕ} (h : t.fixed n) (i : I) (y : t.F i (n + 1)) :
    t.size i (n + 1) y = t.size i n (t.truncate i n y) := by
  have he : Finset.univ.filter (fun z => t.truncate i n z = t.truncate i n y) = {y} := by
    ext z; simp [(h i).1.eq_iff]
  have hs := t.split i n (t.truncate i n y)
  rwa [he, Finset.prod_singleton] at hs

section Counts
variable [Fintype I]

def count (n : ℕ) := ∑ i, Fintype.card (t.F i n)
def bound := ∑ i, Nat.log 2 (t.dim i)

theorem bounded (n : ℕ) : t.count n ≤ t.bound := by
  apply Finset.sum_le_sum
  intro i _
  rw [← t.total i n]
  exact factors_bound _ (t.large i n)

theorem growing : Monotone t.count := monotone_nat_of_le_succ fun n =>
  Finset.sum_le_sum fun i _ => Fintype.card_le_of_surjective _ (t.covered i n)

theorem strict {n : ℕ} (h : ¬t.fixed n) : t.count n < t.count (n + 1) := by
  have he (i : I) := Fintype.card_le_of_surjective _ (t.covered i n)
  apply Finset.sum_lt_sum (fun i _ => he i)
  by_contra! hn
  apply h
  intro i
  exact (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨t.covered i n, le_antisymm (hn i (Finset.mem_univ _)) (he i)⟩

/-- Finiteness and refinement suffice for eventual stability. -/
theorem stabilize : ∃ N, ∀ n ≥ N, t.fixed n := by
  have hf : (Set.range t.count).Finite := (Set.finite_Iic t.bound).subset
    (by rintro _ ⟨n, rfl⟩; exact t.bounded n)
  have he (n : ℕ) : t.count n ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨n, rfl⟩
  have hn : hf.toFinset.Nonempty := ⟨_, he 0⟩
  obtain ⟨N, hN⟩ := hf.mem_toFinset.mp (Finset.max'_mem _ hn)
  refine ⟨N, fun n h => ?_⟩
  by_contra h'
  have hu := Finset.le_max' _ _ (he (n + 1))
  rw [← hN] at hu
  exact (not_lt_of_ge (hu.trans (t.growing h))) (t.strict h')

/-- With the local recurrence, a single round without a split suffices. -/
theorem stabilize_by (recurs : ∀ n, t.fixed n → t.fixed (n + 1)) :
    ∃ N ≤ t.bound, ∀ n ≥ N, t.fixed n := by
  have h : ∃ n ≤ t.bound, t.fixed n := by
    by_contra! hn
    have lower (k : ℕ) (hk : k ≤ t.bound + 1) : k ≤ t.count k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (t.strict (hn k (by omega))))
    exact (Nat.not_succ_le_self _) ((lower _ le_rfl).trans (t.bounded _))
  obtain ⟨N, hN, hf⟩ := h
  exact ⟨N, hN, Nat.le_induction hf fun n _ ih => recurs n ih⟩

end Counts

variable {i : I} {N : ℕ} (x : t.F i N)

/-- A finite continuation, defined even before stabilization. -/
def extend : ∀ k : ℕ, t.F i (N + k)
  | 0 => x
  | k + 1 => surjInv (t.covered i (N + k)) (extend k)

theorem extend_step (k : ℕ) :
    t.truncate i (N + k) (t.extend x (k + 1)) = t.extend x k :=
  rightInverse_surjInv (t.covered i (N + k)) _

theorem unique_continuation (hs : ∀ n ≥ N, t.fixed n)
    (u : ∀ k : ℕ, t.F i (N + k)) (h : u 0 = x)
    (step : ∀ k, t.truncate i (N + k) (u (k + 1)) = u k) :
    u = t.extend x := by
  funext k
  induction k with
  | zero => exact h
  | succ k ih =>
    apply (hs _ (Nat.le_add_right _ _) i).1
    rw [step, t.extend_step, ih]

theorem extend_size (hs : ∀ n ≥ N, t.fixed n) (k : ℕ) :
    t.size i (N + k) (t.extend x k) = t.size i N x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change t.size i (N + k + 1) (t.extend x (k + 1)) = _
    rw [t.same_size (hs (N + k) (Nat.le_add_right _ _)) i (t.extend x (k + 1)), t.extend_step]
    exact ih

def path (a : ℕ) := t.label i (N + (a + 1)) (t.extend x (a + 1)) ⟨a, by omega⟩

private theorem agrees {a k l : ℕ} (ha : a < N + k) (h : k ≤ l) :
    t.label i (N + l) (t.extend x l) ⟨a, by omega⟩ = t.label i (N + k) (t.extend x k) ⟨a, ha⟩ := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    have he := t.keeps i (N + l) (t.extend x (l + 1)) ⟨a, by omega⟩
    rw [t.extend_step] at he
    exact he.trans ih

theorem path_prefix (k : ℕ) (a : Fin (N + k)) :
    t.path x a.val = t.label i (N + k) (t.extend x k) a := by
  rcases le_total (a.val + 1) k with h | h
  · exact (t.agrees x (by omega) h).symm
  · exact t.agrees x a.isLt h

theorem path_injective : Injective (t.path (i := i) (N := N)) := by
  intro x y he
  apply t.separate
  funext a
  exact (t.path_prefix x 0 a).symm.trans ((congrFun he a).trans (t.path_prefix y 0 a))

end HalfTrees
end
end Holant.Residual

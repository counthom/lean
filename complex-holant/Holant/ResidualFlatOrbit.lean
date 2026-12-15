import Holant.ResidualFlatTransfer

/-!
# Transfer spaces specialize on an independent-slot orbit

For the selected input and output slots it suffices to have a change
of bases on each group of slots and an arbitrary invertible mixing
on the remaining indices. Such a change transports the space of
solutions and its first projection by conjugation. This proves the
two rank conditions used for regularity, including the case of an
overall nonzero scalar, absorbed into one of the bases.
-/

namespace Holant.Residual.Detector.Flat
open Matrix Module Classical
noncomputable section

variable {K I W U : Type} [Field K] {s : Set K} {z : K}
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]

section Conjugation
variable (M : (Matrix W W K)ˣ) (N : (Matrix U U K)ˣ)

def rebase : (W × W → K) →ₗ[K] (W × W → K) where
  toFun x := entries (M.val * square x * M.inv)
  map_add' x y := by
    change entries (M.val * (square x + square y) * M.inv) = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c x := by
    change entries (M.val * (c • square x) * M.inv) = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

theorem undo (x) : rebase M⁻¹ (rebase M x) = x := by
  change entries (M.inv * (M.val * square x * M.inv) * M.val) = x
  rw [← Matrix.mul_assoc M.inv, ← Matrix.mul_assoc M.inv, M.inv_val, Matrix.one_mul,
    Matrix.mul_assoc, M.inv_val, Matrix.mul_one, entries_square]

theorem rebase_inj : Function.Injective (rebase M) := Function.LeftInverse.injective (undo M)

def both : (((W × W) ⊕ (U × U)) → K) →ₗ[K] (((W × W) ⊕ (U × U)) → K) where
  toFun v := Sum.elim (rebase M (v ∘ Sum.inl)) (rebase N (v ∘ Sum.inr))
  map_add' x y := by
    change Sum.elim (rebase M (x ∘ Sum.inl + y ∘ Sum.inl))
      (rebase N (x ∘ Sum.inr + y ∘ Sum.inr)) = _
    rw [map_add, map_add]
    funext j
    cases j <;> rfl
  map_smul' c x := by
    change Sum.elim (rebase M (c • (x ∘ Sum.inl))) (rebase N (c • (x ∘ Sum.inr))) = _
    rw [map_smul, map_smul]
    funext j
    cases j <;> rfl

theorem both_inj : Function.Injective (both M N) := by
  apply Function.LeftInverse.injective (g := both M⁻¹ N⁻¹)
  intro x
  change Sum.elim (rebase M⁻¹ (rebase M (x ∘ Sum.inl)))
    (rebase N⁻¹ (rebase N (x ∘ Sum.inr))) = x
  rw [undo, undo]
  funext j
  cases j <;> rfl
end Conjugation

variable [Fintype I] [DecidableEq I] {F G : Matrix U (W × I) K}

def Orbit (F G : Matrix U (W × I) K) : Prop :=
  ∃ (M : (Matrix W W K)ˣ) (N : (Matrix U U K)ˣ) (T : (Matrix I I K)ˣ), ∀ i,
    slice G i = N.val * (∑ j, T.val i j • slice F j) * M.inv

namespace Orbit

theorem symm (h : Orbit F G) : Orbit G F := by
  obtain ⟨M,N,T,he⟩ := h
  refine ⟨M⁻¹,N⁻¹,T⁻¹,fun i => ?_⟩
  have hh (i : I) : N.inv * slice G i * M.val = ∑ j, T.val i j • slice F j := by
    rw [he, ← Matrix.mul_assoc N.inv, ← Matrix.mul_assoc N.inv, N.inv_val,
      Matrix.one_mul, Matrix.mul_assoc, M.inv_val, Matrix.mul_one]
  change slice F i = N.inv * (∑ j, T.inv i j • slice G j) * M.val
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hh,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, T.inv_val, Matrix.one_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem monotone (h : Orbit F G) :
    finrank K (solutions F) ≤ finrank K (solutions G) ∧ finrank K (space F) ≤ finrank K (space G) := by
  obtain ⟨M,N,T,he⟩ := h
  have hg (X Y) (hxy : ∀ i, Y * slice F i = slice F i * X) (i) :
      N.val * Y * N.inv * slice G i = slice G i * (M.val * X * M.inv) := by
    have hh : Y * (∑ j, T.val i j • slice F j) = (∑ j, T.val i j • slice F j) * X := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hxy]
    rw [he, Matrix.mul_assoc _ N.inv, ← Matrix.mul_assoc N.inv, ← Matrix.mul_assoc N.inv,
      N.inv_val, Matrix.one_mul, Matrix.mul_assoc M.val X, ← Matrix.mul_assoc _ M.val, Matrix.mul_assoc _ M.inv,
      M.inv_val, Matrix.mul_one, Matrix.mul_assoc _ Y, ← Matrix.mul_assoc Y, hh]
    simp only [Matrix.mul_assoc]
  have hs (v) (hv : v ∈ solutions F) : both M N v ∈ solutions G :=
    (mem_solutions G _).mpr (hg _ _ ((mem_solutions F _).mp hv))
  have hp (x) (hx : x ∈ space F) : rebase M x ∈ space G := by
    obtain ⟨Y,hY⟩ := (mem_space F _).mp hx
    exact (mem_space G _).mpr ⟨_,hg _ _ hY⟩
  constructor
  · apply LinearMap.finrank_le_finrank_of_injective (f := (both M N).restrict hs)
    exact fun _ _ he => Subtype.ext (both_inj M N (congrArg Subtype.val he))
  · apply LinearMap.finrank_le_finrank_of_injective (f := (rebase M).restrict hp)
    exact fun _ _ he => Subtype.ext (rebase_inj M (congrArg Subtype.val he))

theorem ranks (h : Orbit F G) :
    finrank K (solutions F) = finrank K (solutions G) ∧ finrank K (space F) = finrank K (space G) :=
  ⟨le_antisymm h.monotone.1 h.symm.monotone.1, le_antisymm h.monotone.2 h.symm.monotone.2⟩

end Orbit

variable {A B : K → Matrix U (W × I) K}

theorem regular_space (h : Regular s z A) (ho : ∀ t ∈ s, Orbit (A t) (A z)) :
    ∃ B : Set K, B.Finite ∧ RegularSpace (s \ B) z (fun t => space (A t)) :=
  constant_rank h (fun t ht => (ho t ht).ranks.1) (fun t ht => (ho t ht).ranks.2)

variable {U' I' : Type} [Fintype U'] [DecidableEq U'] [Fintype I'] [DecidableEq I']
  {C : K → Matrix U' (W × I') K}

/-- Two trees with the same root space may have unrelated auxiliary
dimensions. Equality of their transferable spaces persists. -/
theorem equal (h : Regular s z A) (g : Regular s z C) (hs : s.Infinite)
    (ha : ∀ t ∈ s, Orbit (A t) (A z)) (hb : ∀ t ∈ s, Orbit (C t) (C z))
    (he : ∀ t ∈ s, space (A t) = space (C t)) : space (A z) = space (C z) := by
  obtain ⟨P,hP,hp⟩ := regular_space h ha
  obtain ⟨Q,hQ,hq⟩ := regular_space g hb
  have h1 : s \ (P ∪ Q) ⊆ s \ P := fun _ h => ⟨h.1,fun v => h.2 (.inl v)⟩
  have h2 : s \ (P ∪ Q) ⊆ s \ Q := fun _ h => ⟨h.1,fun v => h.2 (.inr v)⟩
  exact (hp.shrink h1).same (hq.shrink h2) (hs.sdiff (hP.union hQ)) (fun t ht => he t ht.1)

end
end Holant.Residual.Detector.Flat

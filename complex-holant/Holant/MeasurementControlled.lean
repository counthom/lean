import Holant.MeasurementExclusions

/-!
# Supported inverses with a changing classical label

Passing to block diagonal matrices and back uses the actual copy diagrams.
A single power rule inverts the entire family on its supports. The complement
is added only inside the proof of Zariski membership. No addition of unrelated
physical gates is used.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {I J D : Type} {k : Subfield ℂ} {Γ : Menu}
variable {a : Bundle I} {c : Bundle J} {b : Bundle D}
variable [Fintype I] [DecidableEq I] {M P : I → Sq D}

theorem Exposed.controlled (h : Exposed k Γ a b M) (hc : Copies k Γ a) :
    Has k Γ (b ⊙ₕ a) (blockDiagonal M) := by
  have he := Draw.perm (.symm (.assoc _ _ _)) (hc.copy true false false)
  have hh := Draw.join (i := a) he h
  apply Draw.without_change (Draw.interchange (Draw.perm (.comm _ _) hh))
  rintro ⟨⟨u,i⟩,⟨v,j⟩⟩
  change (∑ l, copyFn (i,j,l) * M l u v) = blockDiagonal M (u,i) (v,j)
  by_cases hij : i = j <;> simp [blockDiagonal_apply, copyFn, hij]

theorem Copies.uncontrolled (hc : Copies k Γ a)
    (h : Has k Γ (b ⊙ₕ a) (blockDiagonal M)) : Exposed k Γ a b M := by
  unfold Has HasMap at h
  rw [Bundle.dual_pair] at h
  have hh := Draw.perm (.symm (.assoc _ _ _)) (Draw.interchange h)
  have he := Draw.applyRight (a := a) hh (hc.ones true)
  apply Draw.without_change (Draw.perm (.comm _ _) he)
  rintro ⟨i,u,v⟩
  change (∑ l, blockDiagonal M (u,i) (v,l) * 1) = M i u v
  simp [blockDiagonal_apply]

theorem Exposed.weight (h : Exposed k Γ a b M) (hc : Copies k Γ a)
    {f : I → ℂ} (hf : Draw k Γ a f) : Exposed k Γ a b (fun i => f i • M i) := by
  apply Draw.without_change (Draw.join (i := a) (hc.diagonalize hf) h)
  rintro ⟨i,u,v⟩
  simp [diagonal_apply]

omit [Fintype I] [DecidableEq I] in
theorem Exposed.lift_left [DecidableEq J] [Fintype J] (h : Exposed k Γ a b M)
    (hc : Copies k Γ c) : Exposed k Γ (a ⊙ₕ c) b (fun z => M z.1) := by
  have hh := Draw.perm (.symm (.assoc _ _ _)) (Draw.pair (hc.ones true) h)
  apply Draw.without_change (Draw.perm (.prod (.comm _ _) (.refl _)) hh)
  intro z
  exact one_mul _

omit [Fintype I] [DecidableEq I] in
theorem Exposed.lift_right [DecidableEq J] [Fintype J] (h : Exposed k Γ a b M)
    (hc : Copies k Γ c) : Exposed k Γ (c ⊙ₕ a) b (fun z => M z.2) := by
  have hh := Draw.perm (.symm (.assoc _ _ _)) (Draw.pair (hc.ones true) h)
  apply Draw.without_change hh
  intro z
  exact one_mul _

variable [Fintype D]

omit [Fintype I] [DecidableEq I] [Fintype D] in
theorem Exposed.sum_labels [Fintype J] [DecidableEq J] {L : I × J → Sq D}
    (h : Exposed k Γ (a ⊙ₕ c) b L) (hc : Copies k Γ c) :
    Exposed k Γ a b (fun i => ∑ j, L (i,j)) := by
  have hh := Draw.perm (.assoc _ _ _) (Draw.perm (.prod (.comm _ _) (.refl _)) h)
  apply Draw.without_change (Draw.applyLeft (a := c) (hc.ones false) hh)
  intro z
  simp [Matrix.sum_apply]

omit [Fintype I] in
open MvPolynomial in
theorem projected_control_polynomial (P : I → Sq D) :
    Residual.PolynomialMap
      (Residual.blockEntries (D := fun _ : I => D)) Residual.matrixEntries
      (fun B => blockDiagonal (fun i => B i * P i)) := by
  rintro ⟨⟨u,i⟩,⟨v,j⟩⟩
  by_cases hij : i = j
  · subst j
    refine ⟨∑ l, X ⟨i, u, l⟩ * C (P i l v), fun M => ?_⟩
    simp only [map_sum, map_mul, eval_C, eval_X, Residual.matrixEntries,
      Residual.blockEntries, blockDiagonal_apply_eq, Matrix.mul_apply]
  · refine ⟨0, fun M => ?_⟩
    simp only [map_zero, Residual.matrixEntries, blockDiagonal_apply_ne _ _ _ hij]

variable [DecidableEq D]

theorem supported_power (hP : ∀ i, IsIdempotentElem (P i)) (hl : ∀ i, P i * M i = M i)
    (hr : ∀ i, M i * P i = M i) (hu : ∀ i, IsUnit (1 - P i + M i)) :
    PowerPoint (blockDiagonal M) (blockDiagonal fun i => (1 - P i + M i)⁻¹ * P i) := by
  let A (i : I) := 1 - P i + M i
  have he (i : I) (n : ℕ) : M i ^ (n + 1) = A i ^ (n + 1) * P i := by
    induction n with
    | zero =>
      rw [pow_one, pow_one]
      simp only [A, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, (hP i).eq,
        hr, sub_self, zero_add]
    | succ n ih =>
      rw [pow_succ _ (n + 1), pow_succ _ (n + 1), ih, Matrix.mul_assoc,
        Matrix.mul_assoc, hl]
      have hh : A i * P i = M i := by
        simp only [A, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, (hP i).eq,
          hr, sub_self, zero_add]
      rw [hh]
  apply PowerPoint.of_residual
  apply (projected_control_polynomial P).map_zClosure
    (Residual.block_inverse_mem_powers (D := fun _ : I => D) A hu)
  rintro _ ⟨n, rfl⟩
  apply Residual.subset_zClosure
  refine ⟨n, ?_⟩
  dsimp only
  rw [← blockDiagonal_pow]
  exact congrArg blockDiagonal (funext fun i => he i n)

theorem Exposed.support_inverse (h : Exposed k Γ a b M) (hp : Exposed k Γ a b P)
    (hc : Copies k Γ a) (hP : ∀ i, IsIdempotentElem (P i)) (hl : ∀ i, P i * M i = M i)
    (hr : ∀ i, M i * P i = M i) (hu : ∀ i, IsUnit (1 - P i + M i)) :
    ∃ Δ, Extends k Γ Δ ∧ Exposed k Δ a b (fun i => (1 - P i + M i)⁻¹ * P i) := by
  have ho : Over k (blockDiagonal fun i => (1 - P i + M i)⁻¹ * P i) := by
    rintro ⟨u,i⟩ ⟨v,j⟩
    by_cases hij : i = j
    · subst j
      rw [blockDiagonal_apply_eq]
      have hm := (h.pin hc i).over hc.over
      have hpi := (hp.pin hc i).over hc.over
      have ha : Over k (1 - P i + M i) :=
        fun r s => k.add_mem (k.sub_mem (Over.one r s) (hpi r s)) (hm r s)
      have hi : Over k (1 - P i + M i)⁻¹ := Residual.inverse_over_subfield ha (hu i)
      exact hi.mul hpi _ _
    · rw [blockDiagonal_apply_ne _ _ _ hij]
      exact k.zero_mem
  have e := Extends.power hc.over (h.controlled hc) (supported_power hP hl hr hu) ho
  exact ⟨_, e, (hc.keep e).uncontrolled (.named List.mem_cons_self)⟩

end
end Holant.Measurement

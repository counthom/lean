import Holant.ResidualLinearSpecialization

/-!
# Constant-rank kernels and images through a limit

Choose H with A₀ H A₀ = A₀. Then 1 + H(A − A₀) sends the kernel of A
into the kernel of A₀ and is the identity at the limit. The analogous
operator with H on the right carries images in the opposite direction.
The dimension condition turns the inclusions into equalities.
-/

namespace Holant.Residual.Detector
open Matrix Module Classical Polynomial
noncomputable section

variable {K I W J : Type} [Field K] {s : Set K} {z : K}

namespace Regular

theorem shrink {F : K → Matrix W I K} (h : Regular s z F) {t : Set K} (ht : t ⊆ s) :
    Regular t z F := by
  obtain ⟨A,u,hu,ha⟩ := h
  exact ⟨A,u,hu,fun x hx => ha x (Set.insert_subset_insert ht hx)⟩

theorem sub {F G : K → Matrix W I K} (h : Regular s z F) (g : Regular s z G) :
    Regular s z (fun t => F t - G t) := by
  obtain ⟨A,u,hu,ha⟩ := h
  obtain ⟨B,v,hv,hb⟩ := g
  refine ⟨v • A - u • B, u * v, by rw [eval_mul, hu, hv, one_mul], fun t ht => ?_⟩
  have he (A B : Matrix W I K[X]) :
      atPoint (A-B) t = atPoint A t - atPoint B t :=
    Matrix.map_sub _ (map_sub (evalRingHom t)) _ _
  rw [he, atPoint_smul, atPoint_smul, eval_mul, ha _ ht, hb _ ht, smul_sub,
    smul_smul, smul_smul, mul_comm (v.eval t)]

theorem add {F G : K → Matrix W I K} (h : Regular s z F) (g : Regular s z G) :
    Regular s z (fun t => F t + G t) := by
  simpa only [zero_sub, sub_neg_eq_add] using h.sub ((constant s z 0).sub g)

variable [Fintype W] [Fintype I] [DecidableEq I]

theorem generalized_inverse (A : Matrix W I K) : ∃ H, A * H * A = A := by
  let f := Matrix.toLin' A
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨j, hj⟩ := LinearMap.exists_leftInverse_of_injective f.range.subtype
    (LinearMap.ker_eq_bot.mpr f.range.injective_subtype)
  refine ⟨LinearMap.toMatrix' (g.comp j), Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  have he : j (f x) = f.rangeRestrict x := LinearMap.congr_fun hj (f.rangeRestrict x)
  change f (g (j (f x))) = f x
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

omit [Fintype W] in
theorem invertible {F : K → Matrix I I K} (h : Regular s z F) (hu : IsUnit (F z)) :
    ∃ B : Set K, B.Finite ∧ ∀ t ∈ insert z (s \ B), IsUnit (F t) := by
  obtain ⟨A,u,hu',ha⟩ := h
  have hd (t) : A.det.eval t = (atPoint A t).det := RingHom.map_det (evalRingHom t) A
  have hn : A.det ≠ 0 := by
    intro hz
    have hh := hd z
    rw [hz, eval_zero, ha z (Set.mem_insert _ _), hu', one_smul] at hh
    exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero hh.symm
  refine ⟨_, finite_setOfPred_isRoot hn, fun t ht => ?_⟩
  rcases ht with rfl | ⟨ht, ht'⟩
  · exact hu
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hz
  apply ht'
  change A.det.eval t = 0
  rw [hd, ha _ (Set.mem_insert_of_mem _ ht), det_smul, hz, mul_zero]

omit [Fintype W] in
theorem inverse {F : K → Matrix I I K} (h : Regular s z F)
    (hu : ∀ t ∈ insert z s, IsUnit (F t)) : Regular s z (fun t => (F t)⁻¹) :=
  h.solve (constant s z 1) (mulVec_injective_of_isUnit (hu z (Set.mem_insert _ _)))
    (fun t ht => mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hu t ht)))

omit [Fintype W] in
theorem map_eq {A : Matrix I I K} {V W : Submodule K (I → K)} (hu : IsUnit A)
    (hr : finrank K V = finrank K W) (h : Submodule.map A.mulVecLin V ≤ W) :
    Submodule.map A.mulVecLin V = W := by
  have hi : Function.Injective A.mulVecLin := mulVec_injective_of_isUnit hu
  exact Submodule.eq_of_le_of_finrank_le h
    (hr.symm.trans (Submodule.equivMapOfInjective _ hi V).finrank_eq).le

theorem kernels {A : K → Matrix W I K} (h : Regular s z A)
    (hr : ∀ t ∈ s, finrank K (LinearMap.ker (A t).mulVecLin) =
      finrank K (LinearMap.ker (A z).mulVecLin)) :
    ∃ (B : Set K) (S : K → Matrix I I K), B.Finite ∧ Regular s z S ∧ S z = 1 ∧
      ∀ t ∈ insert z (s \ B), IsUnit (S t) ∧
        Submodule.map (S t).mulVecLin (LinearMap.ker (A t).mulVecLin) =
          LinearMap.ker (A z).mulVecLin := by
  obtain ⟨H, hh⟩ := generalized_inverse (A z)
  let S := fun t => 1 + H * (A t - A z)
  have he : S z = 1 := by simp [S]
  have hs : Regular s z S := (constant s z 1).add ((constant s z H).mul (h.sub (constant s z (A z))))
  obtain ⟨B, hb, hu⟩ := hs.invertible (he.symm ▸ isUnit_one)
  refine ⟨B, S, hb, hs, he, fun t ht => ⟨hu _ ht, map_eq (hu _ ht) ?_ ?_⟩⟩
  · rcases ht with rfl | ⟨ht, _⟩
    · rfl
    · exact hr _ ht
  · have hd : A z * S t = A z * H * A t := by
      rw [show S t = _ from rfl, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_sub, hh, add_sub_cancel]
    rintro y ⟨x, hx, rfl⟩
    change (A t) *ᵥ x = 0 at hx
    change (A z) *ᵥ ((S t) *ᵥ x) = 0
    rw [mulVec_mulVec, hd, ← mulVec_mulVec, hx, mulVec_zero]

theorem images [DecidableEq W] {A : K → Matrix W I K} (h : Regular s z A)
    (hr : ∀ t ∈ s, finrank K (LinearMap.range (A t).mulVecLin) =
      finrank K (LinearMap.range (A z).mulVecLin)) :
    ∃ (B : Set K) (S : K → Matrix W W K), B.Finite ∧ Regular s z S ∧ S z = 1 ∧
      ∀ t ∈ insert z (s \ B), IsUnit (S t) ∧
        Submodule.map (S t).mulVecLin (LinearMap.range (A z).mulVecLin) =
          LinearMap.range (A t).mulVecLin := by
  obtain ⟨H, hh⟩ := generalized_inverse (A z)
  let S := fun t => 1 + (A t - A z) * H
  have he : S z = 1 := by simp [S]
  have hs : Regular s z S :=
    (constant s z 1).add ((h.sub (constant s z (A z))).mul (constant s z H))
  obtain ⟨B, hb, hu⟩ := hs.invertible (he.symm ▸ isUnit_one)
  refine ⟨B, S, hb, hs, he, fun t ht => ⟨hu _ ht, map_eq (hu _ ht) ?_ ?_⟩⟩
  · rcases ht with rfl | ⟨ht, _⟩
    · rfl
    · exact (hr _ ht).symm
  · have hd : S t * A z = A t * H * A z := by
      rw [show S t = _ from rfl, Matrix.add_mul, Matrix.one_mul, Matrix.sub_mul,
        Matrix.sub_mul, hh, add_sub_cancel]
    rintro y ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨H *ᵥ (A z *ᵥ x), ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, hd]

end Regular
end
end Holant.Residual.Detector

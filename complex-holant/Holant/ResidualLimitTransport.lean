import Holant.ResidualSpecializedPaths

/-!
# Existence of the limiting transfer

Only the actions off the limit have to be given. A full-column-rank
regular system still has a solution at the limit. The limit therefore
moves each operator on the source algebra to a unique operator of
the target algebra. Full slot ranks make this map multiplicative and
injective. An elementary matrix-unit argument implements it by a
nonsingular matrix over the same field.
-/

namespace Holant.Residual.Detector
open Matrix Module Classical
noncomputable section

variable {K I W U D J : Type} [Field K] {s : Set K} {z : K}

theorem Regular.solvable [Fintype W] [Fintype U] [DecidableEq W]
    {A : K → Matrix U W K} {B : K → Matrix U J K}
    (h : Regular s z A) (g : Regular s z B) (hs : s.Infinite)
    (hz : Function.Injective (A z).mulVec) (he : ∀ t ∈ s, ∃ P, A t * P = B t) :
    ∃ P, A z * P = B z := by
  obtain ⟨T,ht⟩ := left_inverse hz
  have hc := (constant s z T).mul h
  obtain ⟨E,hE,hu⟩ := hc.invertible (ht.symm ▸ isUnit_one)
  have hi := (hc.shrink Set.sdiff_subset).inverse hu
  have hp := hi.mul (((constant s z T).mul g).shrink Set.sdiff_subset)
  refine ⟨_, ((h.shrink Set.sdiff_subset).mul hp).same (g.shrink Set.sdiff_subset) (hs.sdiff hE) ?_⟩
  intro t ht
  obtain ⟨P,hP⟩ := he t ht.1
  have hh := (isUnit_iff_isUnit_det _).mp (hu _ (Set.mem_insert_of_mem _ ht))
  rw [← hP, ← Matrix.mul_assoc T, ← Matrix.mul_assoc _ _ P, nonsing_inv_mul _ hh, Matrix.one_mul]

variable [Fintype D] [DecidableEq D]

theorem column (X : Matrix D D K) (j i : D) :
    X * single j i (1 : K) = ∑ a, X a j • single a i (1 : K) := by
  ext u v
  by_cases hv : v = i
  · subst v
    rw [mul_single_apply_same]
    simp [Matrix.sum_apply,Matrix.single_apply]
  · rw [mul_single_apply_of_ne _ _ _ _ _ hv]
    simp [Matrix.sum_apply,Ne.symm hv]

/-- Matrix units determine the implementing change of basis over K. -/
theorem implementation [Nonempty D] (f : Matrix D D K →ₗ[K] Matrix D D K)
    (hi : Function.Injective f) (hm : ∀ X Y, f (X * Y) = f X * f Y) :
    ∃ M : (Matrix D D K)ˣ, ∀ X, f X = M.val * X * M.inv := by
  obtain ⟨i⟩ := ‹Nonempty D›
  obtain ⟨u,v,hv⟩ : ∃ u v, f (single i i 1) u v ≠ 0 := by
    by_contra! h
    have hh := hi (show f (single i i 1) = f 0 from (Matrix.ext h).trans (map_zero f).symm)
    have hz := congrArg (fun A => A i i) hh
    simp at hz
  let M := Matrix.of fun a j => f (single j i 1) a v
  let L := Matrix.of fun j a => (f (single i i 1) u v)⁻¹ * f (single i j 1) u a
  have he : L * M = 1 := by
    ext j k
    simp only [L,M,Matrix.mul_apply,Matrix.of_apply, mul_assoc,← Finset.mul_sum]
    rw [← Matrix.mul_apply,← hm]
    by_cases h : j = k
    · subst k
      rw [single_mul_single_same,one_mul,inv_mul_cancel₀ hv,one_apply_eq]
    · rw [single_mul_single_of_ne _ _ _ _ h, map_zero,Matrix.zero_apply,mul_zero,one_apply_ne h]
  have hu := (isUnit_iff_isUnit_det M).mpr (isUnit_det_of_left_inverse he)
  have ht (X) : f X * M = M * X := by
    ext a j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [M,Matrix.of_apply]
    rw [← Matrix.mul_apply, ← hm, column, map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]
  refine ⟨hu.unit,fun X => ?_⟩
  change f X = M * X * hu.unit.inv
  rw [← ht, Matrix.mul_assoc, show M * hu.unit.inv = 1 from hu.unit.val_inv,Matrix.mul_one]

variable [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]

namespace Flat

section Point
variable (F : Matrix U (W × I) K) (A : Realization D W K) (B : Realization D U K)

def Moves (M : (Matrix D D K)ˣ) := ∀ X i,
  B.repr (M.val * X * M.inv) * slice F i = slice F i * A.repr X

/-- The slices have no common right kernel. -/
def FullInput := ∀ x : W → K, (∀ i, slice F i *ᵥ x = 0) → x = 0

omit [DecidableEq W] [DecidableEq U] [Fintype U] in
theorem FullInput.cancel (h : FullInput F) {V : Type} {X : Matrix W V K}
    (he : ∀ i, slice F i * X = 0) : X = 0 := by
  ext w v
  exact congrFun (h (fun j => X j v)
    (fun i => funext fun u => congrArg (fun M => M u v) (he i))) w

omit [DecidableEq W] in
theorem implement [Nonempty D] [Fintype I] (hr : Function.Surjective F.mulVec)
    (hi : FullInput F) (f : Matrix D D K →ₗ[K] Matrix D D K)
    (he : ∀ X i, B.repr (f X) * slice F i = slice F i * A.repr X) :
    ∃ M, Moves F A B M := by
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro X hx
    apply A.injective
    rw [map_zero]
    apply FullInput.cancel F hi
    intro i
    rw [← he,hx,map_zero,Matrix.zero_mul]
  have hmul (X Y) : f (X * Y) = f X * f Y := by
    apply B.injective
    apply unique hr
    intro i
    rw [he,B.mul,A.mul,Matrix.mul_assoc,he,
      ← Matrix.mul_assoc _ (slice F i),he,Matrix.mul_assoc]
  obtain ⟨M,hM⟩ := implementation f hinj hmul
  exact ⟨M,fun X i => by rw [← hM]; exact he X i⟩

variable (b c : AlgebraBasis (D × D) D K)

def outMatrix := outgoing F * B.frame c
def inMatrix := incoming F * A.frame b

omit [DecidableEq D] [DecidableEq W] in
theorem outMatrix_injective [Fintype I] (hr : Function.Surjective F.mulVec) :
    Function.Injective (outMatrix F B c).mulVec := by
  intro x y he
  rw [outMatrix, ← mulVec_mulVec, ← mulVec_mulVec, Realization.frame_apply,
    Realization.frame_apply] at he
  apply c.equivFun.symm.injective
  apply B.injective
  apply unique hr
  intro i
  ext u w
  rw [← out_apply,← out_apply]
  exact congrFun he _

theorem solution (M : (Matrix D D K)ˣ) (he : Moves F A B M) :
    outMatrix F B c * action b c M = inMatrix F A b := by
  rw [outMatrix,inMatrix,Matrix.mul_assoc]
  ext x i
  have hh := (transfer F (A.repr (b i)) (B.repr (M.val * b i * M.inv))).mpr (he (b i))
  change outgoing F *ᵥ B.ambient _ = incoming F *ᵥ A.ambient _ at hh
  rw [← B.frame_repr c] at hh
  simp only [Matrix.mul_apply,action_apply]
  exact congrFun hh x

theorem of_solution [Nonempty D] [Fintype I] (hr : Function.Surjective F.mulVec)
    (hi : FullInput F) {P} (hp : outMatrix F B c * P = inMatrix F A b) : ∃ M, Moves F A B M := by
  let f := c.equivFun.symm.toLinearMap.comp (P.mulVecLin.comp b.equivFun.toLinearMap)
  apply implement F A B hr hi f
  intro X
  apply (transfer F _ _).mp
  have he := congrArg (fun Z => Z *ᵥ b.equivFun X) hp
  change (outgoing F * B.frame c * P) *ᵥ _ = (incoming F * A.frame b) *ᵥ _ at he
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Realization.frame_apply,
    Realization.frame_apply, LinearEquiv.symm_apply_apply] at he
  exact he

end Point

variable [Fintype I] [Nonempty D]
  {F : K → Matrix U (W × I) K} {A : K → Realization D W K} {B : K → Realization D U K}
  {M : K → (Matrix D D K)ˣ}

theorem limit_motion (h : Regular s z F) (hs : s.Infinite)
    (ha : Varies s z (fun t => (A t).space)) (hb : Varies s z (fun t => (B t).space))
    (hr : Function.Surjective (F z).mulVec) (hi : FullInput (F z))
    (he : ∀ t ∈ s, Moves (F t) (A t) (B t) (M t)) : ∃ N, Moves (F z) (A z) (B z) N := by
  obtain ⟨E,hE,hp,hq⟩ := ha.joint hb
  obtain ⟨b,hb⟩ := Realization.frames hp
  obtain ⟨c,hc⟩ := Realization.frames hq
  have hg := h.shrink (Set.sdiff_subset (t := E))
  obtain ⟨P,hP⟩ := ((regular_out hg).mul hc).solvable ((regular_in hg).mul hb) (hs.sdiff hE)
    (outMatrix_injective _ _ _ hr) (fun t ht => ⟨_,solution _ _ _ _ _ _ (he t ht.1)⟩)
  exact of_solution _ _ _ _ _ hr hi hP

/-- The local match at the geometric limit is a conclusion. -/
theorem extend (h : Regular s z F) (hs : s.Infinite)
    (ha : Varies s z (fun t => (A t).space)) (hb : Varies s z (fun t => (B t).space))
    (hr : ∀ t ∈ insert z s, Function.Surjective (F t).mulVec) (hi : FullInput (F z))
    (he : ∀ t ∈ s, Moves (F t) (A t) (B t) (M t)) :
    ∃ N, (∀ t ∈ s, N t = M t) ∧ (∀ t ∈ insert z s, Moves (F t) (A t) (B t) (N t)) ∧
      Route s z A B N := by
  obtain ⟨P,hP⟩ := limit_motion h hs ha hb (hr z (Set.mem_insert _ _)) hi he
  let N := fun t => if t ∈ s then M t else P
  have hn (t) (ht : t ∈ insert z s) : Moves (F t) (A t) (B t) (N t) := by
    unfold N
    split
    · next ht' => exact he _ ht'
    · next ht' => rcases ht with rfl | ht; exact hP; exact (ht' ht).elim
  exact ⟨N,fun t ht => ite_eq_left ht,hn,Route.of_tensor h ha hb hr hn⟩

end Flat
end
end Holant.Residual.Detector

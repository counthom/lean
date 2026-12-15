import Holant.ResidualSubspaceSpecialization
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Regular families of subspaces and their intersections

A frame near a parameter gives a regular change of coordinates carrying
the subspace at that parameter to the varying subspace. This description
is stable under constant-rank linear images and constant-dimension
intersections. Equality of two such subspaces persists through the limit.
-/

namespace Holant.Residual.Detector
open Matrix Module Classical Polynomial
noncomputable section

variable {K I W U : Type} [Field K] {s : Set K} {z : K}

theorem Regular.rows {A : K → Matrix W I K} {B : K → Matrix U I K}
    (h : Regular s z A) (g : Regular s z B) :
    Regular s z (fun t => Matrix.fromRows (A t) (B t)) := by
  obtain ⟨P,u,hu,hp⟩ := h
  obtain ⟨Q,v,hv,hq⟩ := g
  refine ⟨Matrix.fromRows (v • P) (u • Q), u * v, by rw [eval_mul, hu, hv, one_mul],
    fun t ht => Matrix.ext ?_⟩
  have he : atPoint (v • P) t = (u*v).eval t • A t := by
    rw [atPoint_smul, hp _ ht, smul_smul, eval_mul, mul_comm]
  have he' : atPoint (u • Q) t = (u*v).eval t • B t := by
    rw [atPoint_smul, hq _ ht, smul_smul, eval_mul]
  rintro (i|i) j
  · exact congrArg (fun M => M i j) he
  · exact congrArg (fun M => M i j) he'

variable [Fintype I] [DecidableEq I]

def RegularSpace (s : Set K) (z : K) (V : K → Submodule K (I → K)) :=
  ∃ S : K → Matrix I I K, Regular s z S ∧ S z = 1 ∧ ∀ t ∈ insert z s, IsUnit (S t) ∧
    Submodule.map (S t).mulVecLin (V z) = V t

namespace RegularSpace

variable {V Y : K → Submodule K (I → K)}

theorem shrink (h : RegularSpace s z V) {t : Set K} (ht : t ⊆ s) : RegularSpace t z V := by
  obtain ⟨S, hs, hz, he⟩ := h
  exact ⟨S, hs.shrink ht, hz, fun x hx => he x (Set.insert_subset_insert ht hx)⟩

theorem projection (V : Submodule K (I → K)) :
    ∃ P : Matrix I I K, LinearMap.range P.mulVecLin = V ∧ LinearMap.ker (1-P).mulVecLin = V := by
  obtain ⟨j,hj⟩ := LinearMap.exists_leftInverse_of_injective V.subtype
    (LinearMap.ker_eq_bot.mpr V.injective_subtype)
  let P := LinearMap.toMatrix' (V.subtype.comp j)
  have he (x) : P *ᵥ x = (j x).val := by
    rw [← Matrix.toLin'_apply, show P = _ from rfl, Matrix.toLin'_toMatrix']
    rfl
  have hf (x : I → K) (hx : x ∈ V) : P *ᵥ x = x := by
    rw [he]; exact congrArg Subtype.val (LinearMap.congr_fun hj ⟨x,hx⟩)
  refine ⟨P, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [mulVecLin_apply, he]; exact (j x).property
    · exact fun x hx => ⟨x,hf x hx⟩
  · ext x
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
    exact ⟨fun h => h.symm ▸ (show P *ᵥ x ∈ V from by rw [he]; exact (j x).property),
      fun hx => (hf _ hx).symm⟩

theorem range (h : RegularSpace s z V) :
    ∃ A : K → Matrix I I K, Regular s z A ∧ ∀ t ∈ insert z s,
      LinearMap.range (A t).mulVecLin = V t := by
  obtain ⟨S, hs, _, he⟩ := h
  obtain ⟨P, hp, _⟩ := projection (V z)
  refine ⟨_, hs.mul (Regular.constant s z P), fun t ht => ?_⟩
  rw [mulVecLin_mul, LinearMap.range_comp, hp, (he _ ht).2]

theorem kernel (h : RegularSpace s z V) :
    ∃ A : K → Matrix I I K, Regular s z A ∧ ∀ t ∈ insert z s,
      LinearMap.ker (A t).mulVecLin = V t := by
  obtain ⟨S, hs, _, he⟩ := h
  obtain ⟨P, _, hp⟩ := projection (V z)
  have hi := hs.inverse (fun t ht => (he t ht).1)
  refine ⟨_, (Regular.constant s z (1-P)).mul hi, fun t ht => ?_⟩
  have hu := (isUnit_iff_isUnit_det _).mp (he _ ht).1
  ext x
  rw [← (he _ ht).2, LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
  constructor
  · intro hx
    refine ⟨(S t)⁻¹ *ᵥ x, ?_, ?_⟩
    · rw [← hp]; exact hx
    · rw [mulVecLin_apply, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  · rintro ⟨y,hy,rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec y (S t)⁻¹ (S t), nonsing_inv_mul _ hu, one_mulVec]
    exact (show y ∈ LinearMap.ker (1-P).mulVecLin from hp.symm ▸ hy)

theorem inclusion (h : RegularSpace s z V) (g : RegularSpace s z Y) (hs : s.Infinite)
    (he : ∀ t ∈ s, V t ≤ Y t) : V z ≤ Y z := by
  obtain ⟨A, ha, hA⟩ := h.range
  obtain ⟨B, hb, hB⟩ := g.kernel
  have hx (t) (ht : t ∈ insert z s) : V t ≤ Y t ↔ B t * A t = 0 := by
    rw [← hA _ ht, ← hB _ ht, LinearMap.range_le_ker_iff, ← mulVecLin_mul]
    constructor
    · intro he
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [zero_mulVec, ← mulVecLin_apply, he, LinearMap.zero_apply]
    · intro he; rw [he, mulVecLin_zero]
  exact (hx z (Set.mem_insert _ _)).mpr ((hb.mul ha).same (Regular.constant s z 0) hs
    (fun t ht => (hx t (Set.mem_insert_of_mem _ ht)).mp (he t ht)))

theorem same (h : RegularSpace s z V) (g : RegularSpace s z Y) (hs : s.Infinite)
    (he : ∀ t ∈ s, V t = Y t) : V z = Y z :=
  le_antisymm (h.inclusion g hs (fun t ht => (he t ht).le))
    (g.inclusion h hs (fun t ht => (he t ht).ge))

variable [Fintype W]

theorem of_kernel {A : K → Matrix W I K} (h : Regular s z A)
    (hv : ∀ t ∈ insert z s, LinearMap.ker (A t).mulVecLin = V t)
    (hr : ∀ t ∈ s, finrank K (V t) = finrank K (V z)) :
    ∃ B : Set K, B.Finite ∧ RegularSpace (s \ B) z V := by
  obtain ⟨B,S,hb,hs,hz,he⟩ := h.kernels (fun t ht => by
    rw [hv _ (Set.mem_insert_of_mem _ ht), hv _ (Set.mem_insert _ _), hr t ht])
  have hi := (hs.shrink (Set.sdiff_subset (s := s) (t := B))).inverse (fun t ht => (he _ ht).1)
  refine ⟨B, hb, _, hi, by simp [hz], fun t ht => ⟨isUnit_nonsing_inv_iff.mpr (he _ ht).1, ?_⟩⟩
  have ht' : t ∈ insert z s := Set.insert_subset_insert Set.sdiff_subset ht
  have hu := (isUnit_iff_isUnit_det _).mp (he _ ht).1
  rw [← hv z (Set.mem_insert _ _), ← (he _ ht).2, ← Submodule.map_comp,
    ← mulVecLin_mul, nonsing_inv_mul _ hu, mulVecLin_one, Submodule.map_id, hv _ ht']

theorem image [DecidableEq W] (h : RegularSpace s z V) {A : K → Matrix W I K}
    (ha : Regular s z A)
    (hr : ∀ t ∈ s, finrank K (Submodule.map (A t).mulVecLin (V t)) =
      finrank K (Submodule.map (A z).mulVecLin (V z))) :
    ∃ B : Set K, B.Finite ∧ RegularSpace (s \ B) z
      (fun t => Submodule.map (A t).mulVecLin (V t)) := by
  obtain ⟨P,hp,he⟩ := h.range
  have hh (t) (ht : t ∈ insert z s) :
      LinearMap.range (A t * P t).mulVecLin = Submodule.map (A t).mulVecLin (V t) := by
    rw [mulVecLin_mul, LinearMap.range_comp, he _ ht]
  obtain ⟨B,S,hb,hs,hz,hS⟩ := (ha.mul hp).images (fun t ht => by
    rw [hh _ (Set.mem_insert_of_mem _ ht), hh _ (Set.mem_insert _ _), hr t ht])
  refine ⟨B, hb, S, hs.shrink Set.sdiff_subset, hz, fun t ht => ?_⟩
  dsimp only
  rw [← hh z (Set.mem_insert _ _), ← hh t (Set.insert_subset_insert Set.sdiff_subset ht)]
  exact hS t ht

omit [Fintype W] in
theorem intersection (h : RegularSpace s z V) (g : RegularSpace s z Y)
    (hr : ∀ t ∈ s, finrank K ↥(V t ⊓ Y t) = finrank K ↥(V z ⊓ Y z)) :
    ∃ B : Set K, B.Finite ∧ RegularSpace (s \ B) z (fun t => V t ⊓ Y t) := by
  obtain ⟨A, ha, hA⟩ := h.kernel
  obtain ⟨B, hb, hB⟩ := g.kernel
  apply of_kernel (ha.rows hb) _ hr
  intro t ht
  rw [← hA _ ht, ← hB _ ht]
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro he
    exact ⟨funext (fun i => congrFun he (.inl i)), funext (fun i => congrFun he (.inr i))⟩
  · rintro ⟨hl,hr⟩
    funext j
    rcases j with i|i
    · exact congrFun hl i
    · exact congrFun hr i

end RegularSpace
end
end Holant.Residual.Detector

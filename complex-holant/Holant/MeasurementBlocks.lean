import Holant.MeasurementFixed
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Orthogonal blocks with repeated labels

A family of projections covers P if its span contains P, each member is
supported on P, and unequal members are orthogonal. Each distinct block
counts once in the sum. A proper subblock has strictly smaller matrix rank.
-/

namespace Holant.Measurement
open Matrix
open scoped ComplexOrder
noncomputable section

variable {I J D : Type*} [Fintype D]
variable {P A : Matrix D D ℂ} {B : I → Matrix D D ℂ}

structure Blocks (B : I → Matrix D D ℂ) (P : Matrix D D ℂ) : Prop where
  root : Projection P
  projection : ∀ i, Projection (B i)
  supported : ∀ i, B i * P = B i
  disjoint : ∀ i j, B i ≠ B j → B i * B j = 0
  full : P ∈ Submodule.span ℂ (Set.range B)

namespace Blocks
variable (h : Blocks B P)
include h

theorem left (i : I) : P * B i = B i :=
  h.root.reverse_support (h.projection i) (h.supported i)

theorem no_split (i : I) (hi : B i = P) (j : I) : B j = 0 ∨ B j = P := by
  by_cases hj : B j = P
  · exact Or.inr hj
  · have hh := h.disjoint j i (fun he => hj (he.trans hi))
    rw [hi, h.supported] at hh
    exact Or.inl hh

theorem sum_distinct [Fintype I] [DecidableEq (Matrix D D ℂ)] :
    ∑ A ∈ Finset.univ.image B, A = P := by
  let S := Finset.univ.image B
  have hs : (∑ A ∈ S, A) * P = ∑ A ∈ S, A := by
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    exact h.supported i
  have ht (X : Matrix D D ℂ) (hx : X ∈ Submodule.span ℂ (Set.range B)) :
      (∑ A ∈ S, A) * X = X := by
    induction hx using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨i, rfl⟩ := he
      rw [Matrix.sum_mul, Finset.sum_eq_single (B i)]
      · exact (h.projection i).idem
      · intro A hA hne
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
        exact h.disjoint j i hne
      · exact fun hn => False.elim (hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | zero => rw [Matrix.mul_zero]
    | add x y _ _ hx hy => rw [Matrix.mul_add, hx, hy]
    | smul a x _ hx => rw [Matrix.mul_smul, hx]
  exact hs.symm.trans (ht P h.full)

end Blocks

theorem Cover.blocks [Fintype I] {T : I → Matrix D D ℂ} (h : Cover T P) (hp : Projection P) :
    Blocks (fun i => normalize (T i)) P where
  root := hp
  projection := h.projection
  supported := h.supported_normalize
  disjoint := h.orthogonal
  full := by
    rw [← h.sum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨c, hc⟩ := h.scalar_multiple i
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem Blocks.subdivide (h : Blocks B P)
    (F : Matrix D D ℂ → J → Matrix D D ℂ)
    (hf : ∀ i, Blocks (F (B i)) (B i)) :
    Blocks (fun s : I × J => F (B s.1) s.2) P where
  root := h.root
  projection s := (hf _).projection _
  supported s := by
    have hs := (hf s.1).supported s.2
    exact calc
      _ = F (B s.1) s.2 * B s.1 * P := congrArg (· * P) hs.symm
      _ = _ := by rw [Matrix.mul_assoc, h.supported, hs]
  disjoint s t hst := by
    by_cases he : B s.1 = B t.1
    · rw [he] at hst ⊢
      exact (hf t.1).disjoint _ _ hst
    · have h₁ := (hf s.1).supported s.2
      have h₂ := (hf t.1).left t.2
      calc
        _ = F (B s.1) s.2 * B s.1 *
              (B t.1 * F (B t.1) t.2) := by rw [h₁, h₂]
        _ = 0 := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B s.1), h.disjoint _ _ he,
            Matrix.zero_mul, Matrix.mul_zero]
  full := by
    apply Submodule.span_le.mpr _ h.full
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_mono ?_ (hf i).full
    rintro _ ⟨s, rfl⟩
    exact ⟨(i,s), rfl⟩

theorem Blocks.compose {n : ℕ} (h : Blocks B P)
    (F : Matrix D D ℂ → (Fin n → I) → Matrix D D ℂ)
    (hf : ∀ i, Blocks (F (B i)) (B i)) :
    Blocks (fun s : Fin (n + 1) → I => F (B (s 0)) (Fin.tail s)) P := by
  have hh := h.subdivide F hf
  refine ⟨h.root, fun s => hh.projection (s 0, Fin.tail s),
    fun s => hh.supported (s 0, Fin.tail s),
    fun s t => hh.disjoint (s 0, Fin.tail s) (t 0, Fin.tail t), ?_⟩
  refine Submodule.span_mono ?_ hh.full
  rintro _ ⟨⟨i,s⟩, rfl⟩
  exact ⟨Fin.cons i s, by simp only [Fin.cons_zero, Fin.tail_cons]⟩

namespace Projection
variable [DecidableEq D]

theorem trace_rank (h : Projection P) : P.trace = (P.rank : ℂ) := by
  have hi : IsIdempotentElem P := h.idem
  have hp : IsIdempotentElem (Matrix.toLin' P) := hi.map Matrix.toLinAlgEquiv'
  have he := (LinearMap.IsIdempotentElem.isProj_range _ hp).trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ D)] at he
  change (LinearMap.toMatrix' (Matrix.toLin' P)).trace = (P.rank : ℂ) at he
  rw [LinearMap.toMatrix'_toLin'] at he
  exact he

theorem zero_of_rank_zero (h : Projection P) (hz : P.rank = 0) : P = 0 := by
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [h.hermitian, h.idem, h.trace_rank, hz, Nat.cast_zero]

theorem rank_lt (h : Projection P) (ha : Projection A) (hs : A * P = A) (hne : A ≠ P) :
    A.rank < P.rank := by
  have hd : Projection (P - A) := by
    constructor
    · rw [conjTranspose_sub, h.hermitian, ha.hermitian]
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h.idem,
        h.reverse_support ha hs, hs, ha.idem, sub_self, sub_zero]
  have hr : (P - A).rank + A.rank = P.rank := by
    have he := hd.trace_rank.symm
    rw [trace_sub, h.trace_rank, ha.trace_rank] at he
    exact_mod_cast eq_sub_iff_add_eq.mp he
  have hn : (P - A).rank ≠ 0 := fun he => hne (sub_eq_zero.mp (hd.zero_of_rank_zero he)).symm
  omega

end Projection
end
end Holant.Measurement

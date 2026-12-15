import Holant.ResidualCharpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The sector trace bound in Lemma 13.4

An arbitrary subalgebra of block diagonal matrices containing the sector projections
has trace rank at least the number of sectors. Equality forces the two conclusions of
(*) on every block, without requiring the blocks to have a common dimension.
-/

namespace Holant.Residual
open Matrix Polynomial

variable {α : Type*} (V : α → Type*)

/-- A family with a square matrix on each sector. -/
abbrev Blocks := ∀ a, Matrix (V a) (V a) ℂ

variable [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Identity in one sector and zero on all the others. -/
def sector [DecidableEq α] (a : α) : Blocks V := fun b => if b = a then 1 else 0

variable {V} [Fintype α]

/-- The trace form of the given block representation of A. -/
noncomputable def traceForm (A : Subalgebra ℂ (Blocks V)) : A →ₗ[ℂ] Module.Dual ℂ A :=
  LinearMap.mk₂ ℂ (fun X Y : A => ∑ a, (X.val a * Y.val a).trace)
    (by intros; simp only [Subalgebra.coe_add, Pi.add_apply, Matrix.add_mul, trace_add,
        Finset.sum_add_distrib])
    (by intros; simp only [Subalgebra.coe_smul, Pi.smul_apply, Matrix.smul_mul, trace_smul,
        Finset.smul_sum])
    (by intros; simp only [Subalgebra.coe_add, Pi.add_apply, Matrix.mul_add, trace_add,
        Finset.sum_add_distrib])
    (by intros; simp only [Subalgebra.coe_smul, Pi.smul_apply, Matrix.mul_smul, trace_smul,
        Finset.smul_sum])

/-- The rank bound supplied by residual maximality. -/
def TraceRankBound (A : Subalgebra ℂ (Blocks V)) : Prop :=
  Module.finrank ℂ (traceForm A).range ≤ Fintype.card α

variable [DecidableEq α] {A : Subalgebra ℂ (Blocks V)}

/-- Evaluate a functional from the image of the trace form on all the sector identities. -/
noncomputable def onSectors (hE : ∀ a, sector V a ∈ A) :
    (traceForm A).range →ₗ[ℂ] (α → ℂ) where
  toFun f a := f.val ⟨sector V a, hE a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onSectors_apply (hE : ∀ a, sector V a ∈ A) (X : A) (a : α) :
    onSectors hE ((traceForm A).rangeRestrict X) a = (X.val a).trace := by
  change (∑ b, (X.val b * sector V a b).trace) = _
  rw [Finset.sum_eq_single a]
  · simp [sector]
  · intro b _ hb
    simp [sector, hb]
  · simp

theorem traceForm_sector_mul (hE : ∀ a, sector V a ∈ A)
    (a : α) (X Y : A) :
    traceForm A (⟨sector V a, hE a⟩ * X) Y = (X.val a * Y.val a).trace := by
  change (∑ b, (sector V a b * X.val b * Y.val b).trace) = _
  rw [Finset.sum_eq_single a]
  · simp [sector]
  · intro b _ hb
    simp [sector, hb]
  · simp

variable [∀ a, Nonempty (V a)]

theorem onSectors_surjective (hE : ∀ a, sector V a ∈ A) :
    Function.Surjective (onSectors hE) := by
  intro f
  let c (a : α) := f a / Fintype.card (V a)
  let Z : Blocks V := ∑ a, c a • sector V a
  have hz : Z ∈ A := A.sum_mem fun a _ => A.smul_mem (hE a) _
  refine ⟨(traceForm A).rangeRestrict ⟨Z, hz⟩, ?_⟩
  funext a
  rw [onSectors_apply]
  change (Z a).trace = f a
  unfold Z
  rw [Finset.sum_apply, Finset.sum_eq_single a]
  · have hd : (Fintype.card (V a) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Pi.smul_apply, sector, ite_true, trace_smul, trace_one, smul_eq_mul, c,
      div_mul_cancel₀ _ hd]
  · intro b _ hb
    simp [sector, Ne.symm hb]
  · simp

theorem traceRank_lower_bound (hE : ∀ a, sector V a ∈ A) :
    Fintype.card α ≤ Module.finrank ℂ (traceForm A).range := by
  simpa only [Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_surjective (onSectors_surjective hE)

theorem TraceRankBound.injective (hr : TraceRankBound A) (hE : ∀ a, sector V a ∈ A) :
    Function.Injective (onSectors hE) := by
  have he : Module.finrank ℂ (traceForm A).range = Module.finrank ℂ (α → ℂ) := by
    rw [Module.finrank_pi]
    exact Nat.le_antisymm hr (traceRank_lower_bound hE)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr
    (onSectors_surjective hE)

/-- The normalized trace is multiplicative on each sector. -/
theorem TraceRankBound.traceLaw (hr : TraceRankBound A) (hE : ∀ a, sector V a ∈ A)
    (a : α) {X Y : Blocks V} (hx : X ∈ A) (hy : Y ∈ A) : TraceLaw (X a) (Y a) := by
  let c := (X a).trace / Fintype.card (V a)
  let E : A := ⟨sector V a, hE a⟩
  have hf : (traceForm A).rangeRestrict (E * ⟨X, hx⟩) =
      (traceForm A).rangeRestrict (E * (c • 1)) := by
    apply hr.injective hE
    funext b
    rw [onSectors_apply, onSectors_apply]
    change (sector V a b * X b).trace =
      (sector V a b * (c • (1 : Matrix (V b) (V b) ℂ))).trace
    by_cases hab : b = a
    · subst b
      have hd : (Fintype.card (V a) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [sector, ite_true, Matrix.one_mul, trace_smul, trace_one, smul_eq_mul,
        c, div_mul_cancel₀ _ hd]
    · simp [sector, hab]
  have he := congrArg (fun f : (traceForm A).range => f.val ⟨Y, hy⟩) hf
  change traceForm A (⟨sector V a, hE a⟩ * ⟨X, hx⟩) ⟨Y, hy⟩ =
    traceForm A (⟨sector V a, hE a⟩ * (c • 1)) ⟨Y, hy⟩ at he
  rw [traceForm_sector_mul, traceForm_sector_mul] at he
  unfold TraceLaw
  change (X a * Y a).trace = ((c • (1 : Matrix (V a) (V a) ℂ)) * Y a).trace at he
  rw [he, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  unfold c
  ring

theorem TraceRankBound.charpoly (hr : TraceRankBound A) (hE : ∀ a, sector V a ∈ A)
    (a : α) {M : Blocks V} (hm : M ∈ A) :
    (M a).charpoly = (X - C ((M a).trace / Fintype.card (V a))) ^ Fintype.card (V a) := by
  let π := Pi.evalAlgHom ℂ (fun b => Matrix (V b) (V b) ℂ) a
  have hm' : M a ∈ A.map π := Subalgebra.mem_map.mpr ⟨M, hm, rfl⟩
  apply charpoly_of_traceLaw hm'
  intro T ht
  obtain ⟨Y, hy, rfl⟩ := Subalgebra.mem_map.mp ht
  exact hr.traceLaw hE a hm hy

end Holant.Residual

import Holant.MeasurementBlocks

/-!
# Bounded refinement on one copy

All labels below are tuples of the original labels. At each step the old
family is restricted to the current block. The two Gram tests are hypotheses
only at nodes of this finite tree. Its depth can be taken to be the original
dimension, irrespective of how often the formulas repeat a projection.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]

def nextBlock (M : I → Matrix D D ℂ) (P : Matrix D D ℂ) : I → Matrix D D ℂ :=
  refinement P (restrictTo P M)

def level (M : I → Matrix D D ℂ) (P : Matrix D D ℂ) :
    (n : ℕ) → (Fin n → I) → Matrix D D ℂ
  | 0, _ => P
  | n + 1, s => level M (nextBlock M P (s 0)) n (Fin.tail s)

/-- Test the old family after restriction. Only the adjoint at the leaves
is needed for the scalar conclusion. -/
def Tested (M : I → Matrix D D ℂ) (P : Matrix D D ℂ) : ℕ → Prop
  | 0 => GramTest (restrictTo P M) ∧ GramTest (fun i => (restrictTo P M i)ᴴ)
  | n + 1 => GramTest (restrictTo P M) ∧ ∀ i, Tested M (nextBlock M P i) n

variable {M : I → Matrix D D ℂ} {P : Matrix D D ℂ} {n : ℕ}

theorem next_blocks (hp : Projection P) (hs : Submodule.span ℂ (Set.range M) = ⊤)
    (ht : GramTest (restrictTo P M)) : Blocks (nextBlock M P) P :=
  ((hp.corner hs).cover ht).blocks hp

theorem level_blocks (hp : Projection P) (hs : Submodule.span ℂ (Set.range M) = ⊤)
    (ht : Tested M P n) : Blocks (level M P n) P := by
  induction n generalizing P with
  | zero =>
    exact ⟨hp, fun _ => hp, fun _ => hp.idem, fun _ _ h => (h rfl).elim,
      Submodule.subset_span ⟨Fin.elim0, rfl⟩⟩
  | succ n ih =>
    rw [Tested] at ht
    have hb := next_blocks hp hs ht.1
    exact hb.compose (fun A => level M A n) (fun i => ih (hb.projection i) (ht.2 i))

/-- The extra alternative permits a branch that has already stabilized to
remain unchanged for all the remaining rounds. -/
theorem level_fixed (hp : Projection P) (hs : Submodule.span ℂ (Set.range M) = ⊤)
    (ht : Tested M P n) (hr : P.rank ≤ n ∨ Corner.Unchanged P (restrictTo P M))
    (s : Fin n → I) :
    let A := level M P n s
    Corner.Unchanged A (restrictTo A M) ∧
      GramTest (restrictTo A M) ∧ GramTest (fun i => (restrictTo A M i)ᴴ) := by
  induction n generalizing P with
  | zero =>
    rw [Tested] at ht
    refine ⟨?_, ht⟩
    rcases hr with hz | he
    · have h0 := hp.zero_of_rank_zero (Nat.eq_zero_of_le_zero hz)
      intro i
      left
      have hh := (next_blocks hp hs ht.1).supported i
      exact hh.symm.trans (by rw [h0, Matrix.mul_zero])
    · exact he
  | succ n ih =>
    rw [Tested] at ht
    have hb := next_blocks hp hs ht.1
    let i := s 0
    refine ih (hb.projection i) (ht.2 i) ?_ (Fin.tail s)
    by_cases he : nextBlock M P i = P
    · right
      rw [he]
      exact hb.no_split i he
    · left
      rcases hr with hr | hr
      · exact Nat.le_of_lt_succ (lt_of_lt_of_le
          (hp.rank_lt (hb.projection i) (hb.supported i) he) hr)
      · have hz : nextBlock M P i = 0 := (hr i).resolve_right he
        rw [hz, Matrix.rank_zero]
        exact Nat.zero_le _

/-- The finite-dimensional refinement of Lemma 12.2, before passage to
the group of rays. All labels, including unused ones, are retained. -/
theorem one_copy_refinement (hs : Submodule.span ℂ (Set.range M) = ⊤)
    (ht : Tested M 1 (Fintype.card D)) :
    let B := level M 1 (Fintype.card D)
    Blocks B 1 ∧ ∀ s i, ∃ c : ℂ,
      (restrictTo (B s) M i)ᴴ * restrictTo (B s) M i = c • B s := by
  have hp : Projection (1 : Matrix D D ℂ) := ⟨conjTranspose_one, Matrix.one_mul _⟩
  have hb := level_blocks hp hs ht
  refine ⟨hb, fun s => ?_⟩
  obtain ⟨he, ht₁, ht₂⟩ := level_fixed hp hs ht (Or.inl (le_of_eq Matrix.rank_one)) s
  exact ((hb.projection s).corner hs).unchanged_scalar ht₁ ht₂ he

end
end Holant.Measurement

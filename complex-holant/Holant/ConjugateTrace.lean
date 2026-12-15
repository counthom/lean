import Holant.TargetControl

/-! # Conjugating the two hypotheses of a trace comparison -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B D I : Type}

def bar (M : Matrix A B ℂ) := Mᴴᵀ

namespace bar

theorem entry (M : Matrix A B ℂ) (i j) : bar M i j = star (M i j) := rfl
@[simp] theorem twice (M : Matrix A B ℂ) : bar (bar M) = M := by ext; simp [entry]
theorem mul [Fintype B] (M : Matrix A B ℂ) (N : Matrix B D ℂ) :
    bar (M * N) = bar M * bar N := by rw [bar,conjTranspose_mul,transpose_mul]; rfl

theorem adj (M : Matrix A B ℂ) : bar Mᴴ = (bar M)ᴴ := by ext; simp [entry]
theorem tensor (M : Matrix A B ℂ) (N : Matrix D I ℂ) :
    bar (M ⊗ₖ N) = bar M ⊗ₖ bar N := by
  ext; simp [entry]

theorem cut [Fintype A] (E : Matrix A B ℂ) (M : Sq A) :
    restrictGate (bar E) (bar M) = bar (restrictGate E M) := by
  rw [restrictGate,restrictGate,mul,mul,adj]

theorem inv [Fintype A] [DecidableEq A] (M : Sq A) : bar M⁻¹ = (bar M)⁻¹ := by
  rw [bar,conjTranspose_nonsing_inv,transpose_nonsing_inv]; rfl

theorem tr [Fintype A] (M : Sq A) : (bar M).trace = star M.trace := by
  rw [bar,trace_transpose,trace_conjTranspose]

end bar

namespace Residual
variable [Fintype A] {F : I → Sq A}

theorem JointRanges.conjugate (h : JointRanges F) : JointRanges (fun i => bar (F i)) := by
  let L := ⨆ i, LinearMap.range (bar (F i)).mulVecLin
  have hc : ∀ z ∈ ⨆ i, LinearMap.range (F i).mulVecLin, star z ∈ L := by
    intro z hz
    refine Submodule.iSup_induction _ (motive := fun v => star v ∈ L) hz ?_ ?_ ?_
    · rintro i _ ⟨v,rfl⟩
      refine Submodule.mem_iSup_of_mem i ⟨star v,?_⟩
      ext j
      simp [mulVec,dotProduct,bar.entry,star_sum]
    · rw [star_zero]
      exact L.zero_mem
    · intro a b ha hb
      rw [star_add]
      exact L.add_mem ha hb
  apply eq_top_iff.mpr
  intro z _
  have g := hc (star z) (by rw [show (⨆ i, LinearMap.range (F i).mulVecLin) = ⊤ from h]; trivial)
  rwa [star_star] at g

theorem TraceLaw.conjugate {X Y : Sq A} (h : TraceLaw X Y) : TraceLaw (bar X) (bar Y) := by
  rw [TraceLaw,← bar.mul,bar.tr,bar.tr,bar.tr,show (X*Y).trace = _ from h]
  simp

variable [Fintype I]

theorem gram_conjugate (F : I → Sq A) : gram (fun i => bar (F i)) = bar (gram F) := by
  simp only [gram,← bar.adj,← bar.mul]
  ext i j
  simp only [Matrix.sum_apply,bar.entry,star_sum]

theorem ReversedTrace.conjugate [DecidableEq A] (h : ReversedTrace F) :
    ReversedTrace (fun i => bar (F i)) := by
  intro i j
  simpa only [bar.mul,bar.adj,bar.inv,gram_conjugate] using (h i j).conjugate

end Residual
end Holant

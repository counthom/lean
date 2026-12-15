import Holant.WireSectors

/-!
# Reassembling the independent sector changes on one physical edge
-/

open Matrix
noncomputable section
namespace Holant.Layout.Sectors
open Classical Replica Residual

variable {A : Type} [Fintype A] [DecidableEq A] (s : Sectors A)
    (U W : Blocks s.V)

def restore : Sq A := ∑ t, s.c.E t * W t * (s.E t)ᴴ
def reset : Sq A := ∑ t, s.E t * U t * s.c.R t

theorem restore_frame (i : s.I) : s.restore W * s.E i = s.c.E i * W i := by
  rw [restore,Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [Matrix.mul_assoc,(s.frame i).eq,Matrix.mul_one]
  · intro j _ h; rw [Matrix.mul_assoc,s.disjoint h,Matrix.mul_zero]
  · simp

theorem reset_insertion (i : s.I) : s.reset U * s.c.E i = s.E i * U i := by
  rw [reset,Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [Matrix.mul_assoc,s.laws.retract,Matrix.mul_one]
  · intro j _ h; rw [Matrix.mul_assoc,s.laws.between h,Matrix.mul_zero]
  · simp

theorem return_restore (i : s.I) : s.c.R i * s.restore W = W i * (s.E i)ᴴ := by
  rw [restore,Matrix.mul_sum,Finset.sum_eq_single i]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s.laws.retract,Matrix.one_mul]
  · intro j _ h
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s.laws.between h.symm,Matrix.zero_mul,Matrix.zero_mul]
  · simp

theorem frame_reset (i : s.I) : (s.E i)ᴴ * s.reset U = U i * s.c.R i := by
  rw [reset,Matrix.mul_sum,Finset.sum_eq_single i]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(s.frame i).eq,Matrix.one_mul]
  · intro j _ h
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s.disjoint h.symm,Matrix.zero_mul,Matrix.zero_mul]
  · simp

theorem undo (e : ∀ i, U i * W i = 1) : s.reset U * s.restore W = 1 := by
  rw [restore,Matrix.mul_sum,← s.cover]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s.reset_insertion,Matrix.mul_assoc (s.E i),
    e,Matrix.mul_one]

def target (i : s.I) (b : Bool) := if b then s.E i else bar (s.E i)
def source (i : s.I) (b : Bool) := if b then s.c.E i else (s.c.R i)ᵀ

theorem frame_target (i : s.I) (b : Bool) : Frame (s.target i b) := by
  cases b
  · exact (s.frame i).conjugate
  exact s.frame i

variable {U W} {a : Bundle A} {g : Change}

theorem aligns (e : ∀ i, U i * W i = 1)
    (p : g.matrix a = s.restore W) (n : g.matrix a.dual = (s.reset U)ᵀ) :
    AlignedCuts a s.c s.E g := by
  refine ⟨U,W,e,fun i => ?_,fun i => ?_⟩
  · rw [p,Matrix.mul_assoc,s.return_restore,← Matrix.mul_assoc,e,Matrix.one_mul]
  rw [n,transpose_transpose,s.reset_insertion,Matrix.mul_assoc,e,Matrix.mul_one]

theorem convert_slot {B : ∀ i, Bundle (s.V i)} {f : Change}
    (p : g.matrix a = s.restore (fun i => (f.matrix (B i).dual)ᵀ))
    (n : g.matrix a.dual = (s.reset (fun i => f.matrix (B i)))ᵀ) (i : s.I) (b : Bool) :
    g.matrix (a.side b) * s.target i b * f.matrix ((B i).side b) = s.source i b := by
  cases b
  · change g.matrix a.dual * (s.E i)ᴴᵀ * f.matrix (B i).dual = (s.c.R i)ᵀ
    rw [n,← transpose_mul,s.frame_reset,transpose_mul,Matrix.mul_assoc,f.dual,Matrix.mul_one]
  change g.matrix a * s.E i * f.matrix (B i) = s.c.E i
  rw [p,s.restore_frame,Matrix.mul_assoc,f.cancel,Matrix.mul_one]

theorem compress_slot (M N : ArrayM) {a : Bundle A} {B : ∀ i, Bundle (s.V i)}
    (e : ∀ i, localSum N (B i) = restrictGate (s.E i) (localSum M a)) (i : s.I) (b : Bool) :
    restrictGate (s.target i b) (localSum M (a.side b)) = localSum N ((B i).side b) := by
  cases b
  · have hx : (bar (s.E i))ᴴ = (s.E i)ᵀ := by ext; simp [bar.entry]
    simp only [Bundle.side_f,dual_local,e,target,Bool.false_eq_true,ite_false,restrictGate,
      hx,transpose_mul,
      Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
    rfl
  exact (e i).symm

end Holant.Layout.Sectors

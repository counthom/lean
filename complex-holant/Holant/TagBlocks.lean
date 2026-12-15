import Holant.TagLimit
import Holant.TargetControl

/-!
# Transport of an exposed table and all its sector cuts
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical Reversed Residual Tower

variable {A D I : Type} {V : I → Type} {a : Bundle A} {d : Bundle D}
    {k k' : Subfield ℂ} {Γ Δ : Menu} {p : TagMap} {g : Change}
    [Fintype A] [DecidableEq A] [Fintype D]
    {F : A → Sq D}

omit [Fintype A] [DecidableEq A] [Fintype D] in
theorem ConeFamily.sample {t : Values Δ} (h : ConeFamily k (changed Δ t) a d F) :
    Sample (coords Δ) labelCells (fun z => ConeFamily k (changed Δ z) a d) t F :=
  (InCone.sample h).map (fun y i => of fun j l => y (i,j,l))
    (fun i => PolyFn.var id i) (fun _ _ h => h)

theorem Models.family (h : Models k Γ p Δ g) (f : ConeFamily k' Δ a.dual d F) :
    ∃ X : A → Sq D, ConeFamily k Γ (p.lower a).dual (p.lower d) X ∧
      ∀ i, readLabel (g.matrix a) X i = g.matrix d * F i * (g.matrix d.dual)ᵀ := by
  let M : Matrix A (D × D) ℂ := of fun i t => F i t.1 t.2
  let N := g.matrix a.dual * M * (g.matrix (ends d))ᵀ
  let X := fun i => of fun u v => N i (u,v)
  have f' := h.cone f
  simp only [TagMap.pair,TagMap.dual] at f'
  refine ⟨X,?_,fun i => ?_⟩
  · change InCone _ _ _ (g.run (a.dual ⊙ₕ ends d) (fun z => M z.1 z.2)) at f'
    rw [g.mat _ _ M] at f'
    exact f'
  have e : (g.matrix a)ᵀ * N = M * (g.matrix (ends d))ᵀ := by
    unfold N
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,g.dual,Matrix.one_mul]
  ext u v
  have hm : readLabel (g.matrix a) X i u v = ((g.matrix a)ᵀ * N) i (u,v) := by
    simp [readLabel,X,Matrix.sum_apply,mul_apply]
  rw [hm,e]
  have hw := g.mat d d.dual (F i)
  rw [Change.run_eq] at hw
  refine Eq.trans ?_ (congrFun hw (u,v))
  simp only [mul_apply,transpose_apply,mulVec,dotProduct,M,of_apply,ends]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)]
   {c : Cuts D V} {E : ∀ t, Matrix D (V t) ℂ}

/-- The physical return and insertion need only be oblique inverses.
The independent block coordinates are common to all tested families. -/
def AlignedCuts (d : Bundle D) (c : Cuts D V) (E : ∀ t, Matrix D (V t) ℂ) (g : Change) :=
  ∃ U W : Blocks V, (∀ t, U t * W t = 1) ∧
    (∀ t, U t * c.R t * g.matrix d = (E t)ᴴ) ∧
    ∀ t, (g.matrix d.dual)ᵀ * c.E t * W t = E t

def twice (c : Cuts D V) : Cuts (D × D) (fun i => V i × V i) :=
  ⟨fun i => c.E i ⊗ₖ c.E i,fun i => c.R i ⊗ₖ c.R i⟩

theorem AlignedCuts.twice (h : AlignedCuts d c E g) :
    AlignedCuts (d ⊙ₕ d) (Replica.twice c) (fun i => E i ⊗ₖ E i) g := by
  obtain ⟨U,W,e,f,l⟩ := h
  refine ⟨fun i => U i ⊗ₖ U i,fun i => W i ⊗ₖ W i,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [← mul_kronecker_mul,e,one_kronecker_one]
  · simp only [Replica.twice,Change.matrix,← mul_kronecker_mul,f,conjTranspose_kronecker]
  · simp only [Replica.twice,Bundle.dual_pair,Change.matrix,← kroneckerMap_transpose,
      ← mul_kronecker_mul,l]

theorem twice_basis {P : I → Sq D} (h : CutBasis P c) :
    CutBasis (double P) (twice c) where
  retract i := by simp only [twice,← mul_kronecker_mul,h.retract,one_kronecker_one]
  proj i := by simp only [twice,double,← mul_kronecker_mul,h.proj]
  off i j hne := by simp [double,← mul_kronecker_mul,h.off i j hne]

end Holant.Replica

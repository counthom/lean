import Holant.TiedImages
import Holant.SheetSlots

/-! # The direct sum of equal-sector products -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied.Grouped
open Classical Replica Residual Network Tower Compression Compression.Sheets
variable {K M U X : Type} [Fintype K] [DecidableEq K] [Fintype M] [Fintype U]
    [Fintype X] {R : M ⊕ U → Edge} {N : X → Node R} {x : Data R N}

section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (V : I → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]

def blocks : Reversed.Cuts (Σ i, V i) V :=
  ⟨fun i => (1 : Sq (Σ i, V i)).submatrix id (Sigma.mk i),
   fun i => (1 : Sq (Σ i, V i)).submatrix (Sigma.mk i) id⟩

omit [Nonempty I] [∀ i, Nonempty (V i)] in
theorem blocks_mul (i j : I) (a : V i) (b : V j) :
    ((blocks V).R i * (blocks V).E j) a b = (1 : Sq (Σ i, V i)) ⟨i,a⟩ ⟨j,b⟩ := by
  exact congrArg (fun A : Sq (Σ i, V i) => A ⟨i,a⟩ ⟨j,b⟩) (Matrix.one_mul 1)

def direct : Sectors (Σ i, V i) where
  I := I
  V := V
  P i := (blocks V).E i * (blocks V).R i
  c := blocks V
  laws := by
    refine ⟨fun i => ?_,fun _ => rfl,fun i j h => ?_⟩
    · ext a b
      rw [blocks_mul,one_apply,one_apply]
      simp
    have e : (blocks V).R i * (blocks V).E j = 0 := by
      ext a b
      rw [blocks_mul,one_apply,ite_eq_right (fun g => h (congrArg Sigma.fst g))]
      rfl
    rw [Matrix.mul_assoc,← Matrix.mul_assoc ((blocks V).R i),e,Matrix.zero_mul,Matrix.mul_zero]
  total := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply,blocks,submatrix_apply]
    exact (Fintype.sum_sigma (fun z : Σ i, V i => (1 : Sq (Σ i, V i)) a z *
      (1 : Sq (Σ i, V i)) z b)).symm.trans
      (congrArg (fun A : Sq (Σ i, V i) => A a b) (Matrix.one_mul 1))

end

abbrev power (K : Type) [Fintype K] [DecidableEq K] (r : Edge) : Edge :=
  letI : Nonempty (Σ i, K → r.sectors.V i) := ⟨⟨Classical.arbitrary _,fun _ => Classical.arbitrary _⟩⟩
  ⟨port (Bundle.atom (Σ i, K → r.sectors.V i) 0 true),
    direct (fun i => K → r.sectors.V i)⟩

end Holant.Layout.Tied.Grouped

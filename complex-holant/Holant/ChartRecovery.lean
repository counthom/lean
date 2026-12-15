import Holant.ChartTest

/-!
# Recovery on one central summand, with arbitrary zero extension
-/

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical Replica

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

def SingleBlock (R : Sq (A × B)) : Prop :=
  ∃ D : PairData A B, R = D.gate ∧ Subsingleton D.d.X

theorem Coordinates.single_top [DecidableEq A] [DecidableEq B]
    {F : I → Matrix B A ℂ} {P : Sq A} {Q : Sq B} {d : SectorAtoms F P Q}
    (c : Coordinates d) (hs : Subsingleton d.X)
    (h : ∀ x, c.localOp x = line (c.D x) ((c.z x)⁻¹ • c.D x)) :
    gramOp F = c.top := by
  have he : gramOp F * gramOp F = gramOp F := by
    apply super_ext
    intro Z
    have hl (x y : d.X) (i : d.S x) (j : d.S y) :
        act (gramOp F * gramOp F) (d.p x i * Z * d.p y j) =
          act (gramOp F) (d.p x i * Z * d.p y j) := by
      obtain rfl := hs.elim x y
      rw [← sq]
      exact c.diagonal_fixed x (h x) Z i j
    have hZ : Z = ∑ x, ∑ i, ∑ y, ∑ j, d.p x i * Z * d.p y j := by
      simp only [← Matrix.mul_sum,d.total,Matrix.mul_one,← Matrix.sum_mul,Matrix.one_mul]
    rw [hZ]
    simp only [act_sum,hl]
  apply tendsto_nhds_unique _ c.limit.1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,pow_succ]
  exact (pow_mul_of_fixed he m).symm

namespace TransferChart

variable {R : Sq (A × B)} {Γ : Menu} {k : Subfield ℂ} {a : Bundle A} (d : TransferChart R)

theorem gate (he : gramOp (normalized d.F) = d.bases.top) :
    R = (d.bases.pairs.push d.left.conjugate d.right).gate := by
  have hk : kraus d.F = kraus (slices d.bases.pairs.mat) := by
    rw [← transfer_gram]
    change kraus d.F = transfer d.bases.pairs.gate
    rw [← undo_normalization d.posA d.posB,quarter,quarter,d.bases.unnormalized he,d.bases.transfer_pairs]
  apply transfer_injective
  rw [d.equation,hk,← transfer_push,PairData.gate,PairData.push_mat]
  let W := d.E.map star ⊗ₖ d.D
  change transfer (extendBy W (d.bases.pairs.mat * d.bases.pairs.matᴴ)) =
    transfer ((W*d.bases.pairs.mat)*(W*d.bases.pairs.mat)ᴴ)
  simp only [extendBy,conjTranspose_mul,Matrix.mul_assoc]

theorem single [DecidableEq A] (test : SquareTest k Γ a)
    (p : ConeMap k Γ a a (d.E * d.Eᴴ)) (g : ConeMap k Γ (ends a) (ends a) d.H)
    (h : Subsingleton d.atoms.X) : SingleBlock R :=
  ⟨_,d.gate (d.bases.single_top h (d.local_line test p g h)),h⟩

end TransferChart
end Holant

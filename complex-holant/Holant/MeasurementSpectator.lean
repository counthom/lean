import Holant.MeasurementChanges
import Holant.MeasurementEmbedding

/-!
# Removing an exchange on the common spectator

The physical realignment of a lifted operator carries a swap of the two
first factors. Left multiplication by the partial exchange removes it.
Its trace relative to the sector trace gives the size of the second factor.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {W A D T : Type}

def TraceEmbedding.reindex [Fintype W] [Fintype A] (e : W ≃ A) : TraceEmbedding A W where
  repr :=
    { toFun := fun X => X.submatrix e e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  mul X Y := (submatrix_mul_equiv X Y e e e).symm
  copies := 1
  positive := Nat.one_pos
  trace X := by
    rw [Nat.cast_one, one_mul]
    exact e.sum_comp (fun i => X i i)

section
variable (D) [DecidableEq D]

theorem lifted_as_kron (X : Sq (T × T)) :
    lifted D X = ((1 : Sq (D × D)) ⊗ₖ X).submatrix
      (Equiv.prodProdProdComm D T D T) (Equiv.prodProdProdComm D T D T) := by
  ext ⟨⟨a, i⟩, ⟨b, j⟩⟩ ⟨⟨c, k⟩, ⟨d, l⟩⟩
  simp [lifted, liftBlock, Equiv.prodProdProdComm, one_apply, Prod.mk.injEq, ite_mul]

theorem lifted_kron (X Y : Sq T) :
    lifted D (X ⊗ₖ Y) = ((1 : Sq D) ⊗ₖ X) ⊗ₖ ((1 : Sq D) ⊗ₖ Y) := by
  ext ⟨⟨a, i⟩, ⟨b, j⟩⟩ ⟨⟨c, k⟩, ⟨d, l⟩⟩
  simp [lifted, liftBlock, one_apply, ite_mul, mul_ite, ite_and]
  split_ifs <;> rfl

theorem bend_lifted (X : Sq (T × T)) : bend (lifted D X) = lifted D (bend X) := by
  ext ⟨⟨a, i⟩, ⟨b, j⟩⟩ ⟨⟨c, k⟩, ⟨d, l⟩⟩
  simp only [bend, lifted, liftBlock, of_apply, eq_comm (a := d)]

theorem reverse_lifted (X : Sq (T × T)) :
    reversePair (lifted D X) = lifted D (reversePair X) := by
  ext ⟨⟨a, i⟩, ⟨b, j⟩⟩ ⟨⟨c, k⟩, ⟨d, l⟩⟩
  simp only [reversePair, lifted, liftBlock, submatrix_apply, Prod.swap_prod_mk, of_apply,
    and_comm]

variable [Fintype D] [Fintype T]

def TraceEmbedding.liftPair [Nonempty D] : TraceEmbedding (T × T) ((D × T) × (D × T)) :=
  (TraceEmbedding.reindex (Equiv.prodProdProdComm D T D T)).after
    (TraceEmbedding.spectatorLeft (D × D))

theorem TraceEmbedding.liftPair_repr [Nonempty D] (P : Sq (T × T)) :
    (liftPair D).repr P = lifted D P := (lifted_as_kron D P).symm

variable (T) [DecidableEq T]

def swapFirst : Sq ((D × T) × (D × T)) :=
  (1 : Sq ((D × T) × (D × T))).submatrix flipShared id

theorem swapFirst_mul (P : Sq ((D × T) × (D × T))) :
    swapFirst D T * P = P.submatrix flipShared id := by
  ext x y
  simp [swapFirst, mul_apply, one_apply]

theorem swapFirst_trace :
    (swapFirst D T).trace = Fintype.card (D × T) * (Fintype.card T : ℂ) := by
  have hd (a b : D) (i j : T) : (swapFirst D T).diag ((a, i), (b, j)) =
      if b = a then 1 else 0 := by
    simp [swapFirst, one_apply, flipShared, Prod.mk.injEq, eq_comm (a := a)]
  have ha (a : D) : (∑ b : D, ∑ _ : T, if b = a then (1 : ℂ) else 0) = Fintype.card T := by
    rw [Finset.sum_comm]
    simp
  simp only [trace, Fintype.sum_prod_type, hd, ha]
  simp [Fintype.card_prod]
  ring

theorem realigned_lifted (P : Super T T) :
    swapFirst D T * realigned (lifted D P) = lifted D (realigned P) := by
  rw [swapFirst_mul]
  ext ⟨⟨a, i⟩, ⟨b, j⟩⟩ ⟨⟨c, k⟩, ⟨d, l⟩⟩
  exact exchanged_apply D P a b c d i k l j

end
end
end Holant.Measurement

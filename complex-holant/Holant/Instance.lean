import Holant.StructuralClassification
import Holant.InputCompression

/-!
# Ordinary finite instances without orientations

A vertex chooses a member of the finite signature set. Each edge has
exactly two ports, with no restriction on the incident vertices.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica

variable {I X E : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [Fintype E] {F : Finset (Signature I)} {k : Subfield ℂ}

def tupleEquiv (I : Type) : (n : ℕ) → (Fin n → I) ≃ Tuple I n
  | 0 => Equiv.ofUnique _ Unit
  | n+1 => (Fin.consEquiv (n := n) (fun _ => I)).symm.trans
      ((Equiv.refl I).prodCongr (tupleEquiv I n))

abbrev domainPort (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] :=
  Tower.port (Bundle.atom I 0 true)

def inputPacking (n : ℕ) (s : Fin n → Bool) :
    Packing (fun j => (domainPort I).wire.side (s j)) where
  ι := Tuple I n
  slots := signed I 0 n s
  place := tupleEquiv I n
  law f := by
    induction n with
    | zero => simp [signed,Layout.marks]
    | succ n ih =>
      rw [Fin.sum_univ_succ,signed]
      have g : (domainPort I).wire.side (s 0) = Bundle.atom I 0 (s 0) := by
        cases s 0 <;> rfl
      rw [g]
      exact congrArg (Layout.marks (Bundle.atom I 0 (s 0)) (fun x => f x 0) + ·)
        (ih (fun j => s j.succ) (fun x j => f x j.succ))

structure Instance (F : Finset (Signature I)) (X E : Type) where
  label : X → F
  edge : ∀ i, Fin (label i).val.arity → E
  twice : ∀ e, Nat.card {p : Σ i, Fin (label i).val.arity // edge p.1 p.2 = e} = 2

namespace Instance

variable (H : Instance F X E)

abbrev Pin := Σ i, Fin (H.label i).val.arity
def edgeOf (a : H.Pin) := H.edge a.1 a.2

def colors (e : E) : {a : H.Pin // H.edgeOf a = e} ≃ Bool :=
  Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card,Fintype.card_bool]; exact H.twice e)

def ports (i : X) : Ports E where
  I := Fin (H.label i).val.arity
  edge := H.edge i
  sign j := H.colors (H.edge i j) ⟨⟨i,j⟩,rfl⟩

omit [Fintype I] [Nonempty I] [DecidableEq I] [Fintype E] in
theorem closed : Compression.Closed H.ports :=
  ((Equiv.sigmaFiberEquiv H.edgeOf).symm.trans ((Equiv.sigmaCongrRight H.colors).trans
    (Equiv.sigmaEquivProd E Bool))).bijective

def value :=
  ∑ z : E → I, ∏ i, (H.label i).val.value (tupleEquiv I _ (fun j => z (H.edge i j)))

abbrev types (_ : E) := domainPort I

def tables : Inputs (types (I := I)) H.ports :=
  fun i a => (H.label i).val.value (tupleEquiv I _ a)

def state := pack _ H.ports H.tables

theorem value_eq : closedValue H.state = H.value := by
  rw [closedValue,state,tensor_pack]
  rfl

theorem available : Available k (Signature.initial F) H.state := by
  intro i
  rw [state,tensor_pack]
  let p := inputPacking (I := I) _ (H.ports i).sign
  refine ⟨p,?_⟩
  have g : Draw k (Signature.initial F) p.slots (H.label i).val.value :=
    .named (Signature.mem_initial (H.label i).property (H.ports i).sign)
  apply (actual g).same
  intro a
  exact congrArg (H.label i).val.value (p.place.apply_symm_apply a).symm

omit [Fintype E] in
include H in
theorem live (e : E) : Live (Signature.initial F) (types (I := I) e).wire := by
  obtain ⟨⟨i,j⟩,_⟩ := H.closed.surjective (e,true)
  intro A n h
  obtain ⟨rfl,rfl⟩ : A = I ∧ n = 0 := h
  exact input_used F (H.label i).property (Nat.ne_of_gt ((Nat.zero_le j.val).trans_lt j.isLt))

end Instance
end Holant

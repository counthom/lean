import Holant.ResidualPartitions

/-!
# The tensor decomposition at one slot for any finite number of neighbours

We test the actual one- and two-copy marginals of the tensor. No frame,
factor, transfer-algebra decomposition, dimension identity or bound on the
number of sites is assumed.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {A B C J : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]

def OrdinaryTest (H : Sq (A × B)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (F : I → Sq A), ReversedTrace F ∧ TestedPair F H

def DoubledTest (H : Sq (A × B × C)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (G : I → Sq (A × A)), ReversedTrace G ∧ TestedDoubled G H

variable [Nonempty A]

theorem OrdinaryTest.block {H : Sq (A × B)} (h : OrdinaryTest H)
    (hu : IsUnit (partialLeft H)) : Nonempty (PairBlock H) := by
  obtain ⟨I, f, F, hf, he⟩ := h
  exact he.block hf hu

variable {V D : J → Type} [Fintype J] [DecidableEq J] [∀ j, Fintype (V j)]

/-- Ordinary sector tests for the three groups at each split and the
projected Gram test for the doubled triangle. A site may be trivial. -/
structure SlotTests (f : Matrix A (∀ j, V j) ℂ) : Prop where
  joint : ∀ {i : J} {s : Finset J} (hi : i ∉ s), OrdinaryTest (grouped f hi)
  site : ∀ {i : J} {s : Finset J} (hi : i ∉ s), OrdinaryTest (dropRight (grouped f hi))
  rest : ∀ {i : J} {s : Finset J} (hi : i ∉ s), OrdinaryTest (dropMiddle (grouped f hi))
  doubled : ∀ {i : J} {s : Finset J} (hi : i ∉ s), DoubledTest (grouped f hi)

variable {f : Matrix A (∀ j, V j) ℂ} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  {T : ∀ j, TraceEmbedding (D j) A}

theorem Builds.empty (hu : IsUnit (f * fᴴ)) : Builds T ∅ (Through f ∅) where
  unital j hj := (Finset.notMem_empty j hj).elim
  adjoint j hj := (Finset.notMem_empty j hj).elim
  commute j hj := (Finset.notMem_empty j hj).elim
  inside j hj := (Finset.notMem_empty j hj).elim
  size := by
    have hh : {X | Through f ∅ X} = (Submodule.span ℂ {(1 : Sq A)} : Set (Sq A)) := by
      ext X
      exact (Through.empty hu X).trans
        ((exists_congr fun _ => eq_comm).trans Submodule.mem_span_singleton.symm)
    rw [hh, Submodule.span_eq, finrank_span_singleton (by exact one_ne_zero),
      Finset.prod_empty, one_pow]

namespace SlotTests
variable [∀ j, DecidableEq (V j)] (h : SlotTests f) (hu : IsUnit (f * fᴴ))
include h hu

theorem build (hr : ∀ i, Realizes (T i) (ToSlot f i)) (s : Finset J) :
    Builds T s (Through f s) := by
  induction s using Finset.induction_on with
  | empty => exact Builds.empty hu
  | @insert i s hi ih =>
    have he : IsUnit (partialLeft (grouped f hi)) := by rw [grouped_partial]; exact hu
    obtain ⟨d⟩ := (h.joint hi).block he
    obtain ⟨b⟩ := (h.site hi).block (by rw [partial_dropRight]; exact he)
    obtain ⟨c⟩ := (h.rest hi).block (by rw [partial_dropMiddle]; exact he)
    obtain ⟨I, g, G, hg, ht⟩ := h.doubled hi
    have hl := Builds.leaf (hr i)
    rw [show ToSlot f i = Transfers (dropRight (grouped f hi)) from
      funext fun X => propext (toSlot_iff f hi X)] at hl
    rw [show Through f s = Transfers (dropMiddle (grouped f hi)) from
      funext fun X => propext (through_smaller f hi X)] at ih
    rw [show Through f (insert i s) = Transfers (grouped f hi) from
      funext fun X => propext (through_insert f hi X)]
    have hh := Builds.merge (Z := slotCut f hi) hl ih (Finset.disjoint_singleton_left.mpr hi)
      d b c he ht hg
    rw [Finset.singleton_union] at hh
    exact hh

theorem frame [∀ j, Nonempty (D j)] (hr : ∀ i, Realizes (T i) (ToSlot f i)) :
    Nonempty (TensorFrame T) :=
  (h.build hu hr Finset.univ).finish (Through.all hu)

theorem one (i : J) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nonempty E)
      (R : TraceEmbedding E A), Realizes R (ToSlot f i) := by
  have hi := Finset.notMem_empty i
  obtain ⟨d⟩ := (h.site hi).block (by rw [partial_dropRight, grouped_partial]; exact hu)
  refine ⟨d.D, inferInstance, inferInstance, inferInstance, d.factor, ?_⟩
  rw [show ToSlot f i = Transfers (dropRight (grouped f hi)) from
    funext fun X => propext (toSlot_iff f hi X)]
  exact d.realizes (by rw [partial_dropRight, grouped_partial]; exact hu)

theorem decomposition :
    ∃ (E : J → Type) (_ : ∀ j, Fintype (E j)) (_ : ∀ j, DecidableEq (E j))
      (_ : ∀ j, Nonempty (E j)) (R : ∀ j, TraceEmbedding (E j) A),
      (∀ j, Realizes (R j) (ToSlot f j)) ∧ Nonempty (TensorFrame R) := by
  choose E e r n R hr using h.one hu
  exact ⟨E, e, r, n, R, hr, h.frame hu hr⟩

end SlotTests
end
end Holant.Residual

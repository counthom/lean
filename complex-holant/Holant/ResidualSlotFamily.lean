import Holant.ResidualSlot

/-!
# One system of factors per slot and sector

The active words of a fixed sector share the same first coordinate
space. Every other slot may have different dimensions at different
words. Collective full support is imposed before extracting any
individual full-rank marginal.
-/

namespace Holant.Residual
open Matrix Measurement Classical
open scoped ComplexOrder
noncomputable section

variable {A J X I : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J] [DecidableEq J]

def siteState {V : J → Type} [∀ j, Fintype (V j)]
    (f : Matrix A (∀ j, V j) ℂ) (i : J) : Sq (A × V i) :=
  dropRight (grouped f (Finset.notMem_empty i))

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem siteState_partial {V : J → Type} [∀ j, Fintype (V j)]
    (f : Matrix A (∀ j, V j) ℂ) (i : J) : partialLeft (siteState f i) = f * fᴴ := by
  rw [siteState, partial_dropRight, grouped_partial]

variable {V : X → J → Type} [∀ x j, Fintype (V x j)]
  {f : ∀ x : X, Matrix A (∀ j, V x j) ℂ}

/-- The two common tests can use arbitrary supersets of the specified
marginals and diagonal contractions. The ordinary and doubled triangles
are tested on the corresponding grouped tensors at each active word. -/
structure FamilyTests (f : ∀ x : X, Matrix A (∀ j, V x j) ℂ) : Prop where
  active : ∀ x, f x ≠ 0
  partitions : ∀ x, SlotTests (f x)
  first : ∃ (I : Type) (_ : Fintype I) (L : I → Sq A),
    ReversedTrace L ∧ ∀ x, f x * (f x)ᴴ ∈ Set.range L
  second : ∀ j, ∃ (I : Type) (_ : Fintype I) (G : I → Sq (A × A)),
    ReversedTrace G ∧ ∀ x, jointCross (siteState (f x) j) (siteState (f x) j) ∈ Set.range G

variable [Fintype X]

theorem individual_full [Fintype I] {L : I → Sq A} (h : ReversedTrace L)
    (ht : ∀ x, f x * (f x)ᴴ ∈ Set.range L) (hn : ∀ x, f x ≠ 0)
    (hu : IsUnit (∑ x, f x * (f x)ᴴ)) (x : X) : IsUnit (f x * (f x)ᴴ) := by
  have hh : (∑ x, f x * (f x)ᴴ) ∈ Submodule.span ℂ (Set.range L) :=
    Submodule.sum_mem _ fun y _ => Submodule.subset_span (ht y)
  have he : f x * (f x)ᴴ ≠ 0 := by
    intro he
    exact hn x (trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [he, trace_zero]))
  obtain ⟨i, hi⟩ := ht x
  rw [← hi] at he ⊢
  exact (h.proportional (jointRanges_of_unit_span hh hu) he).1

namespace FamilyTests
variable (h : FamilyTests f) (hu : IsUnit (∑ x, f x * (f x)ᴴ))
include h hu

theorem full (x : X) : IsUnit (f x * (f x)ᴴ) := by
  obtain ⟨I, e, L, hf, ht⟩ := h.first
  exact individual_full hf ht h.active hu x

variable [∀ x j, DecidableEq (V x j)]

theorem shared (x y : X) (j : J) : ToSlot (f x) j = ToSlot (f y) j := by
  let hi := Finset.notMem_empty j
  have hx : IsUnit (partialLeft (siteState (f x) j)) := by rw [siteState_partial]; exact h.full hu x
  have hy : IsUnit (partialLeft (siteState (f y) j)) := by rw [siteState_partial]; exact h.full hu y
  obtain ⟨d⟩ := ((h.partitions x).site hi).block hx
  obtain ⟨e⟩ := ((h.partitions y).site hi).block hy
  obtain ⟨I, u, L, hl, ht⟩ := h.first
  obtain ⟨K, v, G, hg, hz⟩ := h.second j
  have he := same_transfers d e hx hy hl hg
    (by rw [partial_dropRight, grouped_partial]; exact ht x)
    (by rw [partial_dropRight, grouped_partial]; exact ht y) (hz x) (hz y)
  funext M
  exact propext ((toSlot_iff (f x) hi M).trans ((he M).trans (toSlot_iff (f y) hi M).symm))

theorem decomposition :
    ∃ (D : J → Type) (_ : ∀ j, Fintype (D j)) (_ : ∀ j, DecidableEq (D j))
      (_ : ∀ j, Nonempty (D j)) (T : ∀ j, TraceEmbedding (D j) A),
      (∀ x j, Realizes (T j) (ToSlot (f x) j)) ∧ Nonempty (TensorFrame T) := by
  have hx : Nonempty X := by
    by_contra! h0
    exact hu.ne_zero (by simp)
  obtain ⟨x⟩ := hx
  obtain ⟨D, a, b, c, T, ht, he⟩ := (h.partitions x).decomposition (h.full hu x)
  exact ⟨D, a, b, c, T, fun y j => by rw [h.shared hu y x j]; exact ht j, he⟩

end FamilyTests
end
end Holant.Residual

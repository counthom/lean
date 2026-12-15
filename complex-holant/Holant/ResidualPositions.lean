import Holant.ResidualSitePair

/-!
# An endpoint for each ordered pair of different slots

The involution interchanging endpoints has no fixed points. One
orientation of every unordered pair is selected by an arbitrary
enumeration of the finite set of original sites.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {I : Type} {V : I → Type} {D : ∀ i, Neighbour i → Type}

abbrev End (I : Type) := Σ i : I, Neighbour i

def other (p : End I) : End I := ⟨p.2.val, ⟨p.1, p.2.property.symm⟩⟩

theorem other_other (p : End I) : other (other p) = p := rfl

theorem other_ne (p : End I) : p ≠ other p :=
  fun h => p.2.property (congrArg Sigma.fst h.symm)

variable [Fintype I] [DecidableEq I]

def oriented (I : Type) [Fintype I] [DecidableEq I] : Finset (End I) :=
  Finset.univ.filter fun p => Fintype.equivFin I p.1 < Fintype.equivFin I p.2.val

theorem end_matching : Matching other (oriented I) where
  flip := other_other
  distinct := other_ne
  choose p := by
    have hh := (Fintype.equivFin I).injective.ne p.2.property.symm
    simp only [oriented, other, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left hh)

variable [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i j, Fintype (D i j)] [∀ i j, DecidableEq (D i j)]
  {T : ∀ i j, TraceEmbedding (D i j) (V i)}
  {v : (∀ i, V i) → ℂ}

/-- The exact moves between the indicated physical factors. -/
def physicalMoves (T : ∀ i j, TraceEmbedding (D i j) (V i))
    (v : (∀ i, V i) → ℂ) (p : End I)
    (X : Sq (AtEnd D p)) (Y : Sq (AtEnd D (other p))) : Prop :=
  jointMove (linkState v p.1 p.2)
    ((T p.1 p.2).repr X) ((T (other p).1 (other p).2).repr Y)

omit [∀ i j, DecidableEq (D i j)] in
theorem physical_iff (p : End I) (X : Sq (AtEnd D p)) (Y : Sq (AtEnd D (other p))) :
    physicalMoves T v p X Y ↔
      Moves v p.1 (other p).1 ((T p.1 p.2).repr X) ((T (other p).1 (other p).2).repr Y) :=
  (moves_iff_joint v p.1 p.2 _ _).symm

variable (hr : ∀ i j, Realizes (T i j) (ToSlot (rowAt v i) j))

include hr in
theorem physical_partner (p : End I) (X : Sq (AtEnd D p)) :
    ∃ Y, physicalMoves T v p X Y := by
  have he := (hr p.1 p.2).image ((T p.1 p.2).repr X)
  obtain ⟨Y, hy⟩ := (toSlot_moves v p.1 p.2 _).mp (he.mpr ⟨X, rfl⟩)
  have hh := (toSlot_moves v (other p).1 (other p).2 Y).mpr
    ⟨(T p.1 p.2).repr X, Eq.symm hy⟩
  obtain ⟨N, hn⟩ := ((hr (other p).1 (other p).2).image Y).mp hh
  exact ⟨N, (physical_iff p X N).mpr (by rw [hn]; exact hy)⟩

include hr in
theorem physical_both (p : End I) : BothWays (physicalMoves T v p) where
  left := physical_partner hr p
  right Y := by
    obtain ⟨X, he⟩ := physical_partner hr (other p) Y
    exact ⟨X, (physical_iff p X Y).mpr (Eq.symm ((physical_iff _ _ _).mp he))⟩

variable (U : ∀ i, TensorFrame (T i))

theorem physical_entries {p : End I} {X : Sq (AtEnd D p)} {Y : Sq (AtEnd D (other p))}
    (h : physicalMoves T v p X Y) : Moves (entries U v) p (other p) X Y :=
  entries_moves U ((physical_iff p X Y).mp h)

include hr in
theorem entries_both (p : End I) : BothWays (Moves (entries U v) p (other p)) where
  left X := by
    obtain ⟨Y, hy⟩ := (physical_both hr p).left X
    exact ⟨Y, physical_entries U hy⟩
  right Y := by
    obtain ⟨X, hx⟩ := (physical_both hr p).right Y
    exact ⟨X, physical_entries U hx⟩

theorem pairAt_moves (p : End I) (x : EndTuple D) :
    Intertwines (physicalMoves T v p) (pairAt (entries U v) x p (other p)) := by
  intro X Y hh
  rw [pairAt, Matrix.mul_smul, Matrix.smul_mul,
    slice_intertwines (other_ne p) _ _ _ _ (physical_entries U hh)]

end
end Holant.Residual

import Holant.ResidualSectorWords

/-!
# A single table of nonsingular pairs for the entire labelled family

The chosen frames depend on one endpoint sector. Each matrix in the
table depends on only two endpoint sectors and is nonsingular whenever
that combination occurs. All dependence on the remaining labels enters
the single scalar for the word.
-/

namespace Holant.Residual.SectorWords
open Matrix Measurement Classical
noncomputable section

variable {I X : Type} [Fintype I] [DecidableEq I] {F : SectorWords I X}

namespace Frames
variable (S : F.Frames)

abbrev dims (x : X) (i : I) := S.D i (F.mark x i)
abbrev embedding (x : X) (i : I) := S.T i (F.mark x i)
abbrev bases (x : X) (i : I) := S.U i (F.mark x i)

abbrev Words := ∀ x, PairedWord (S.bases x) (F.value x)

theorem words : Nonempty S.Words :=
  ⟨fun x => (pair_formula (S.bases x) (F.active x) (S.represents x)).some⟩

abbrev Factor (p : End I) (a : F.S p.1) := S.D p.1 a p.2
abbrev Pair (p : End I) (a : F.S p.1) (b : F.S (other p).1) :=
  Matrix (S.Factor p a) (S.Factor (other p) b) ℂ

def term (w : S.Words) (p : End I) (a : F.S p.1) (b : F.S (other p).1)
    (x : F.AtBoth p a b) : S.Pair p a b :=
  cast (congrArg₂ (S.Pair p) x.2.1 x.2.2) ((w x.1).pair p)

def relation (p : End I) (a : F.S p.1) (b : F.S (other p).1) (x : F.AtBoth p a b) :=
  pairMoves (S.T p.1 a p.2) (S.T (other p).1 b (other p).2) (F.link p a b x)

theorem term_spec (w : S.Words) (p : End I) (a : F.S p.1) (b : F.S (other p).1)
    (x : F.AtBoth p a b) :
    NonsingularPair (S.term w p a b x) ∧ BothWays (S.relation p a b x) ∧
      Intertwines (S.relation p a b x) (S.term w p a b x) := by
  obtain ⟨x, hx, hy⟩ := x
  subst a b
  exact ⟨(w x).nonsingular p, (w x).both p, (w x).transport p⟩

theorem term_compare [Fintype X] (h : F.Tests) (w : S.Words) (p : End I)
    (a : F.S p.1) (b : F.S (other p).1) (x y : F.AtBoth p a b) :
    ∃ c : ℂ, c ≠ 0 ∧ S.term w p a b y = c • S.term w p a b x := by
  obtain ⟨_, he⟩ := h.links p a b x y
  obtain ⟨hx, hf, ht⟩ := S.term_spec w p a b x
  obtain ⟨hy, _, hs⟩ := S.term_spec w p a b y
  exact same_pair_ray hf he hx hy ht hs

def table (w : S.Words) (p : End I) (a : F.S p.1) (b : F.S (other p).1) : S.Pair p a b :=
  if h : Nonempty (F.AtBoth p a b) then S.term w p a b h.some else 0

theorem table_nonsingular (w : S.Words) (p : End I) (a : F.S p.1) (b : F.S (other p).1)
    (h : Nonempty (F.AtBoth p a b)) : NonsingularPair (S.table w p a b) := by
  rw [table, dite_eq_left h]
  exact (S.term_spec w p a b _).1

theorem table_ray [Fintype X] (h : F.Tests) (w : S.Words) (x : X) (p : End I) :
    ∃ c : ℂ, c ≠ 0 ∧ (w x).pair p =
      c • S.table w p (F.mark x p.1) (F.mark x (other p).1) := by
  have he : Nonempty (F.AtBoth p (F.mark x p.1) (F.mark x (other p).1)) := ⟨⟨x, rfl, rfl⟩⟩
  rw [table, dite_eq_left he]
  exact S.term_compare h w p _ _ he.some ⟨x, rfl, rfl⟩

end Frames

/-- Literal factorization after choosing one common system of frames.
The table is fixed even at the level of matrices, with all scale factors
absorbed into the scalar of the word. -/
structure FixedPairs (S : F.Frames) where
  M : ∀ p a b, S.Pair p a b
  scale : X → ℂ
  nonzero : ∀ x, scale x ≠ 0
  nonsingular : ∀ p a b, Nonempty (F.AtBoth p a b) → NonsingularPair (M p a b)
  entry : ∀ x y, entries (S.bases x) (F.value x) y =
    scale x * ∏ p ∈ oriented I, M p (F.mark x p.1) (F.mark x (other p).1) (y p) (y (other p))

theorem FixedPairs.reconstruct {S : F.Frames} (P : FixedPairs S) (x : X)
    (z : ∀ i, F.Local x i) :
    F.value x z = ∑ y : ∀ i j, S.dims x i j,
      (∏ i, (S.bases x i).cols (z i) (y i)) *
      (P.scale x * ∏ p ∈ oriented I,
        P.M p (F.mark x p.1) (F.mark x (other p).1)
          (y p.1 p.2) (y (other p).1 (other p).2)) := by
  have he := congrFun (recover_entries (S.bases x) (F.value x)) z
  simp only [mulVec, dotProduct, across, of_apply, P.entry] at he
  exact he.symm

variable [Fintype X]

theorem Tests.fixed (h : F.Tests) (S : F.Frames) : Nonempty (FixedPairs S) := by
  obtain ⟨w⟩ := S.words
  choose c hn he using S.table_ray h w
  refine ⟨{ M := S.table w
            scale := fun x => (w x).scale * ∏ p ∈ oriented I, c x p
            nonzero := fun x => mul_ne_zero (w x).nonzero
              (Finset.prod_ne_zero_iff.mpr fun p _ => hn x p)
            nonsingular := S.table_nonsingular w
            entry := ?_ }⟩
  intro x y
  rw [(w x).entry]
  simp only [he, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_assoc]

/-- Simultaneous pairing for arbitrary finite sectors and arbitrary
finite arity, from collective supports and the specified common tests. -/
theorem Tests.paired_family (h : F.Tests) : ∃ S : F.Frames, Nonempty (FixedPairs S) := by
  obtain ⟨S⟩ := h.frames
  exact ⟨S, h.fixed S⟩

end
end Holant.Residual.SectorWords

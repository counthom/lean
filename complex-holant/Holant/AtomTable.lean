import Holant.AtomMatching

/-!
# A single pair matrix for all words at the given endpoints

Intertwining all the two-slot marginals specifies the same matrix ray
as intertwining any one of them whenever the factors are paired.
-/

open Matrix
noncomputable section
namespace Holant.Residual
open Classical Measurement

variable {A B D P W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]
  (L : TraceEmbedding D A) (R : TraceEmbedding P B) (H : W → Sq (A × B))

def CommonPair (M : Matrix D P ℂ) : Prop :=
  NonsingularPair M ∧ ∀ x, Intertwines (pairMoves L R (H x)) M

def commonPair : Matrix D P ℂ :=
  if h : ∃ M, CommonPair L R H M then h.choose else 0

theorem commonPair_spec [Nonempty D] (hl : ∀ x y, ∃ c : ℂ, H y = c • H x)
    (x : W) {M : Matrix D P ℂ} (hm : NonsingularPair M)
    (hb : BothWays (pairMoves L R (H x))) (hi : Intertwines (pairMoves L R (H x)) M) :
    CommonPair L R H (commonPair L R H) ∧ ∃ c : ℂ, c ≠ 0 ∧ M = c • commonPair L R H := by
  have hex : ∃ N, CommonPair L R H N := by
    refine ⟨M,hm,fun y X Y he => ?_⟩
    obtain ⟨c,hc⟩ := hl y x
    exact hi X Y (jointMove_of_scalar hc he)
  rw [commonPair,dite_eq_left hex]
  have hs := hex.choose_spec
  exact ⟨hs,same_pair_ray hb (one_smul ℂ _).symm hs.1 hm (hs.2 x) hi⟩

end Holant.Residual

namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}

variable {i : X} {t : Active y i}

/-- The vertex, its two slots, their sectors and the two factor indices
determine the matrix. No word occurs in the arguments. -/
def table (a : Analysis k R N y) (n : ℕ) (i : X) (j : (N i).I) (l : Neighbour j)
    (u : (R ((N i).edge j)).sectors.I) (v : (R ((N i).edge l.val)).sectors.I)
    (p : a.axisAt n ⟨(N i).edge j,u⟩) (q : a.axisAt n ⟨(N i).edge l.val,v⟩) :=
  commonPair (representation _ ((N i).sign j) p) (representation _ ((N i).sign l.val) q)
    ((words y i).link ⟨j,l⟩ u v)

variable (h : a.Stable n)

def matrixAt (p : a.LocalEnd n t) :=
  a.table n i p.1 ⟨(mate h p).1,distinct h p⟩ ((N i).sector t.val p.1)
    ((N i).sector t.val (mate h p).1) p.2 (mate h p).2

theorem pair_intertwines (p : a.LocalEnd n t) :
    Intertwines (exchange p (mate h p)) (pair h p) := by
  intro X Y e
  have he := slice_intertwines ((matching h t).distinct p) _ (a.anchor n t) X Y (exchange_moves X Y e)
  rw [pair,pairAt,Matrix.mul_smul,Matrix.smul_mul,he]

theorem table_spec (p : a.LocalEnd n t) :
    NonsingularPair (matrixAt h p) ∧ ∃ c : ℂ, c ≠ 0 ∧ pair h p = c • matrixAt h p := by
  let q := mate h p
  let l : Neighbour p.1 := ⟨q.1,distinct h p⟩
  let r : End (N i).I := ⟨p.1,l⟩
  let H := (words y i).link r ((N i).sector t.val p.1) ((N i).sector t.val q.1)
  let x : (words y i).AtBoth r ((N i).sector t.val p.1) ((N i).sector t.val q.1) := ⟨t,rfl,rfl⟩
  have he : pairMoves (physical p) (physical q) (H x) = exchange p q := by
    funext A B
    exact propext (moves_iff_joint (row R N y i t.val) p.1 l _ _).symm
  have ht := a.regular i
  have hs := commonPair_spec (physical p) (physical q) H (ht.links (a.minimum.display i) r _ _) x
    (pair_nonsingular h p) (by rw [he]; exact exchanges h p) (by rw [he]; exact pair_intertwines h p)
  exact ⟨hs.1.1,hs.2⟩

end Holant.Layout.Network.Analysis

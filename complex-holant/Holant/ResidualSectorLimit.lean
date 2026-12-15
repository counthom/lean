import Holant.ResidualJoinedLimit
import Holant.ResidualSlotChanges

/-!
# Limit theorem from a single reduced representative

The data at one ordinary parameter consist of full slot ranks, a
two-sided atom presentation and the local movements of the reduced
pairs. Other ordinary parameters arise from the common sector bases,
using the contragredient at the second incidence. At the limit one
needs only the independent-slot orbits of the indicated trees. In
particular the lap with side slots open need not stay in one orbit.
-/

namespace Holant.Residual
open Matrix Classical IsLocalRing Detector
noncomputable section

namespace Detector
open Flat
variable {k W U D I : Type} [Field k] [Fintype W] [DecidableEq W] [Fintype D]
  {s : Set k} {x z : k} {M : k → BasisChange W k}

namespace Tree

structure Wire (P Q : Tree W k) (s : Set k) (x z : k) (M : k → BasisChange W k) : Prop where
  left : Regular s z P.tensor
  right : Regular s z Q.tensor
  ranks : FullInput (P.tensor x) ∧ FullInput (Q.tensor x) ∧ Function.Surjective (Q.tensor x).mulVec
  ordinary : ∀ t ∈ s, (∃ L, Shift (P.tensor x) (P.tensor t) (M t) L) ∧
    ∃ N, Shift (Q.tensor x) (Q.tensor t) (dual (M t)) N
  leftLimit : Orbit (P.tensor x) (P.tensor z)
  rightLimit : Orbit (Q.tensor x) (Q.tensor z)
  joinedLimit : Orbit (join (Q.tensor x) (P.tensor x)) (join (Q.tensor z) (P.tensor z))

namespace Wire
variable {P Q : Tree W k}

theorem joined (h : P.Wire Q s x z M) (hx : x ∈ s) : P.Joined Q s z := by
  refine ⟨⟨h.left,?_⟩,⟨h.right,?_⟩,?_,x,hx,h.ranks⟩
  · intro t ht
    obtain ⟨_,hg⟩ := (h.ordinary t ht).1
    exact hg.symm.orbit.trans h.leftLimit
  · intro t ht
    obtain ⟨_,hg⟩ := (h.ordinary t ht).2
    exact hg.symm.orbit.trans h.rightLimit
  · intro t ht
    obtain ⟨⟨_,hg⟩,⟨_,hf⟩⟩ := h.ordinary t ht
    exact (hf.joined hg).symm.orbit.trans h.joinedLimit

theorem atom (h : P.Wire Q s x z M) {A : Realization D W k} (ha : A.space = P.common Q x)
    (t : k) (ht : t ∈ s) : (Flat.change A (M t)).space = P.common Q t := by
  obtain ⟨⟨_,hg⟩,⟨_,hf⟩⟩ := h.ordinary t ht
  exact hf.across_space hg ha

end Wire
end Tree

namespace Flat

variable [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {G : k → Matrix U (W × I) k} {N : k → BasisChange U k}

structure Site (G : k → Matrix U (W × I) k) (s : Set k) (x z : k)
    (M : k → BasisChange W k) (N : k → BasisChange U k) : Prop where
  regular : Regular s z G
  ranks : FullInput (G x) ∧ Function.Surjective (G x).mulVec
  ordinary : ∀ t ∈ s, Shift (G x) (G t) (M t) (N t)
  atLimit : Orbit (G x) (G z)

theorem Site.local_orbit (h : Site G s x z M N) (hx : x ∈ s) : Local G s z :=
  ⟨h.regular,fun t ht => (h.ordinary t ht).symm.orbit.trans h.atLimit,x,hx,h.ranks⟩

end Flat
end Detector

namespace Chain.System.AlgebraicFrames.Table
variable {S E X : Type} {d : System S E X} {O : ValuationSubring ℂ}
  {F : d.AlgebraicFrames O} {hd : d.Local} (R : F.Table hd)
  {W : S → Type} [∀ u, Fintype (W u)] [∀ u, DecidableEq (W u)]
  {I : E → Type} [∀ e, Fintype (I e)] [∀ e, DecidableEq (I e)] {k : Type} [Field k]
  {r : ℕ} {s : Set k} {x z : k}

/-- Recover the limiting atom copies and matrices from one reference
tuple, for all paths and laps on the retained transitions. -/
theorem specialize_reference (ht : d.Tested) (φ : ResidueField O →+* k)
    (hs : s.Infinite) (hx : x ∈ s) (hr : (r : k) ≠ 0)
    (P Q : ∀ u, d.dim u = r → Tree (W u) k)
    (G : ∀ e, k → Matrix (W (d.dst e)) (W (d.src e) × I e) k)
    (M : ∀ u, k → Flat.BasisChange (W u) k)
    (hj : ∀ u h, (P u h).Wire (Q u h) s x z (M u))
    (hg : ∀ e, d.dim (d.src e) = r → Flat.Site (G e) s x z (M (d.src e)) (M (d.dst e)))
    (A : ∀ u, d.dim u = r → Realization (Fin r) (W u) k)
    (ha : ∀ u h, (A u h).space = (P u h).common (Q u h) x)
    (he : ∀ e (h : d.dim (d.src e) = r), Flat.Moves (G e x)
      (A _ h) (A _ ((same_dim hd e).trans h)) (R.lift φ r e)) :
    ∃ (B : ∀ u, d.dim u = r → Realization (Fin r) (W u) k) (N : E → Cover.GL k r),
      (∀ u h, (B u h).space = (P u h).common (Q u h) z) ∧
      (∀ e (h : d.dim (d.src e) = r), Flat.Moves (G e z) (B _ h)
        (B _ ((same_dim hd e).trans h)) (N e)) ∧
      (∀ {u v es fs}, Walk d.src d.dst u v es → Walk d.src d.dst u v fs →
        es.length = fs.length → d.dim u = r → d.dim v = r →
        ∃ c : k, c ≠ 0 ∧ (Cover.read N fs).val = c • (Cover.read N es).val) ∧
      (∀ {u es}, Walk d.src d.dst u u es → d.dim u = r →
        ((Cover.read (R.reduced r) es).val.trace = 0 ↔ (Cover.read N es).val.trace = 0)) := by
  exact R.specialize_joined ht φ hs hr P Q G (fun u h => (hj u h).joined hx)
    (fun e h => (hg e h).local_orbit hx) (fun u h t _ => Flat.change (A u h) (M u t))
    (fun u h => (hj u h).atom (ha u h)) (fun e h t ht => ((hg e h).ordinary t ht).motion (he e h))

end Chain.System.AlgebraicFrames.Table
end
end Holant.Residual

import Holant.ResidualSpecialization
import Holant.ResidualFlatGluing

/-!
# Simultaneous recovery of atom algebras and transports at the limit

For every atom use the two half trees and the tree joining them. The
orbits for these and for single transitions are independent. The
matrix-algebra presentations and local motions need be supplied only
at the ordinary parameters. At the limit one obtains the two-sided
matrix algebras, motions through the local tensors, projective
comparison on paths and the trace test on laps.
-/

namespace Holant.Residual
open Matrix Classical IsLocalRing Detector
noncomputable section

namespace Detector
variable {k W U D I : Type} [Field k] [Fintype W] [DecidableEq W] [Fintype D]
  {s : Set k} {z : k}

namespace Tree

/-- Two open trees on a wire, in opposite coordinates. The joined
tree moves in its own local orbit. It suffices to check the ranks at
one ordinary parameter. -/
structure Joined (P Q : Tree W k) (s : Set k) (z : k) : Prop where
  left : P.Local s z
  right : Q.Local s z
  joined : ∀ t ∈ s, Flat.Orbit (Flat.join (Q.tensor t) (P.tensor t))
    (Flat.join (Q.tensor z) (P.tensor z))
  ranks : ∃ t ∈ s, Flat.FullInput (P.tensor t) ∧ Flat.FullInput (Q.tensor t) ∧
    Function.Surjective (Q.tensor t).mulVec

def common (P Q : Tree W k) (t : k) := P.space t ⊓ Submodule.map flip (Q.space t)

theorem Joined.complete {P Q : Tree W k} (h : P.Joined Q s z)
    (A : ∀ t, t ∈ s → Realization D W k)
    (he : ∀ t ht, (A t ht).space = P.common Q t) :
    ∃ B : k → Realization D W k, (∀ t ht, B t = A t ht) ∧
      (∀ t ∈ insert z s, (B t).space = P.common Q t) ∧ TwoSides s z B := by
  obtain ⟨t,ht,hp,hq,hu⟩ := h.ranks
  have hp' := h.left.2 t ht
  have hq' := h.right.2 t ht
  obtain ⟨C,hC⟩ := Flat.copy_across hq hp hu (hq'.fullInput hq) (hp'.fullInput hp)
    (hq'.fullOutput hu) (h.joined t ht) (A t ht) (he t ht)
  let B := fun x => if hx : x ∈ s then A x hx else C
  have hb (x) (hx : x ∈ insert z s) : (B x).space = P.common Q x := by
    unfold B
    split
    · exact he _ _
    · next hn =>
      rcases hx with rfl | hx
      · exact hC
      · exact (hn hx).elim
  exact ⟨B,fun _ ht => dite_eq_left ht,hb,P,Q,h.left,h.right,hb⟩

end Tree

namespace Flat

variable [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {G : k → Matrix U (W × I) k}

structure Local (G : k → Matrix U (W × I) k) (s : Set k) (z : k) : Prop where
  regular : Regular s z G
  orbit : ∀ t ∈ s, Orbit (G t) (G z)
  ranks : ∃ t ∈ s, FullInput (G t) ∧ Function.Surjective (G t).mulVec

theorem Local.input (h : Local G s z) : FullInput (G z) := by
  obtain ⟨t,ht,hi,_⟩ := h.ranks
  exact (h.orbit t ht).fullInput hi

theorem Local.output (h : Local G s z) (t) (ht : t ∈ insert z s) :
    Function.Surjective (G t).mulVec := by
  obtain ⟨x,hx,_,ho⟩ := h.ranks
  have hz := (h.orbit x hx).fullOutput ho
  rcases ht with rfl | ht
  · exact hz
  · exact (h.orbit _ ht).symm.fullOutput hz

end Flat
end Detector

namespace Chain.System.AlgebraicFrames.Table
variable {S E X : Type} {d : System S E X} {O : ValuationSubring ℂ}
  {F : d.AlgebraicFrames O} {hd : d.Local} (R : F.Table hd)
  {W : S → Type} [∀ u, Fintype (W u)] [∀ u, DecidableEq (W u)]
  {I : E → Type} [∀ e, Fintype (I e)] [∀ e, DecidableEq (I e)] {k : Type} [Field k]
  {r : ℕ} {s : Set k} {z : k}

/-- Specialization over the residue extension, at any fixed atom
size. Apply to a retained system if only the live edges are used. -/
theorem specialize_joined (ht : d.Tested) (φ : ResidueField O →+* k)
    (hs : s.Infinite) (hr : (r : k) ≠ 0)
    (P Q : ∀ u, d.dim u = r → Tree (W u) k)
    (G : ∀ e, k → Matrix (W (d.dst e)) (W (d.src e) × I e) k)
    (hj : ∀ u h, (P u h).Joined (Q u h) s z)
    (hg : ∀ e, d.dim (d.src e) = r → Flat.Local (G e) s z)
    (A : ∀ u, d.dim u = r → ∀ t, t ∈ s → Realization (Fin r) (W u) k)
    (ha : ∀ u h t ht, (A u h t ht).space = (P u h).common (Q u h) t)
    (he : ∀ e (h : d.dim (d.src e) = r), ∀ t ht, Flat.Moves (G e t)
      (A _ h t ht) (A _ ((same_dim hd e).trans h) t ht) (R.lift φ r e)) :
    ∃ (B : ∀ u, d.dim u = r → Realization (Fin r) (W u) k) (N : E → Cover.GL k r),
      (∀ u h, (B u h).space = (P u h).common (Q u h) z) ∧
      (∀ e (h : d.dim (d.src e) = r), Flat.Moves (G e z) (B _ h)
        (B _ ((same_dim hd e).trans h)) (N e)) ∧
      (∀ {u v es fs}, Walk d.src d.dst u v es → Walk d.src d.dst u v fs →
        es.length = fs.length → d.dim u = r → d.dim v = r →
        ∃ c : k, c ≠ 0 ∧ (Cover.read N fs).val = c • (Cover.read N es).val) ∧
      (∀ {u es}, Walk d.src d.dst u u es → d.dim u = r →
        ((Cover.read (R.reduced r) es).val.trace = 0 ↔ (Cover.read N es).val.trace = 0)) := by
  choose B hB using fun u h => (hj u h).complete (A u h) (ha u h)
  obtain ⟨N,hN⟩ := R.specialize ht φ hs hr B G (fun u h => (hB u h).2.2)
    (fun e h => (hg e h).regular) (fun e h => (hg e h).output)
    (fun e h => (hg e h).input) (fun e h t ht => by
      rw [(hB _ _).1 t ht,(hB _ _).1 t ht]
      exact he e h t ht)
  exact ⟨fun u h => B u h z,N,fun u h => (hB u h).2.1 z (Set.mem_insert _ _),hN⟩

end Chain.System.AlgebraicFrames.Table
end
end Holant.Residual

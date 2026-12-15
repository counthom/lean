import Holant.EdgeSupport
import Holant.InputPhysical

/-!
# Common coordinates at source and limit

Trace is constant along the replay. The already chosen finite list
of charts can therefore supply coordinates for the active space.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}

variable {A B I : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

theorem same_size {P Q : Sq A} {F : Matrix A I ℂ} {J : Matrix A B ℂ} {L : Matrix B A ℂ}
    (j : L * J = 1) (l : J * L = P) (h : Aligned Q F) (e : Q.trace = P.trace) :
    Fintype.card B = Fintype.card I := by
  rw [← h.split.2,trace_mul_comm,h.split.1,← l,trace_mul_comm J,j,trace_one,trace_one] at e
  exact_mod_cast e.symm

theorem Aligned.reindex {Q : Sq A} {F : Matrix A I ℂ} (h : Aligned Q F) (e : B ≃ I) :
    Aligned Q (F.submatrix id e) := by
  refine ⟨Path.frame_reindex h.frame e,?_,by rw [Path.gram_reindex,h.image]⟩
  exact (submatrix_mul_equiv Q F id (Equiv.refl _) e).trans (by rw [h.fixes])

theorem restrict_reindex {M : Sq A} {F : Matrix A I ℂ}
    (h : IsUnit (restrictGate F M)) (e : B ≃ I) :
    IsUnit (restrictGate (F.submatrix id e) M) := by
  have g : restrictGate (F.submatrix id e) M = (restrictGate F M).submatrix e e := by
    unfold restrictGate
    rw [conjTranspose_submatrix]
    have r := submatrix_mul_equiv Fᴴ M e (Equiv.refl _) id
    change Fᴴ.submatrix e id * M = (Fᴴ * M).submatrix e id at r
    rw [r]
    exact submatrix_mul_equiv _ _ e (Equiv.refl _) e
  rw [g]
  exact (isUnit_submatrix_equiv _ _).mpr h

structure Reduction (k : Subfield ℂ) (Δ : Menu) (x y : State W G) (v : Values (catalogue x))
    (c : Closed G) (e : E) (q : Tower.Port) where
  P : Sq (W e).ι
  Q : Sq (W e).ι
  F : Matrix (W e).ι q.ι ℂ
  carried : Carries (catalogue x) v (tag W e) P Q
  code : Tower.Encoding k Δ (W e) q P
  aligned : Aligned Q F
  fixes : F * Fᴴ * marginal c y (e,true) = marginal c y (e,true)
  unit : IsUnit (restrictGate F (marginal c y (e,true)))

theorem reduce_edge {ps : List Tower.Port} {v : Values (catalogue x)}
    (c : Closed G) (u : Balanced y) (nz : ∀ i, tensor y i ≠ 0)
    (h : Follows (wires W G) x y v) (a : Available k Γ x) (l : ∀ e, Live Γ (W e).wire)
    (e : E) (b : Tower.Atlas k Γ Δ (W e) ps) :
    ∃ q ∈ ps, Nonempty (Reduction k Δ x y v c e q) := by
  obtain ⟨P,Q,I,fi,d,n,F,m⟩ := edge_image c u nz h e
  have hp : P ≠ 0 := by
    intro hz
    exact m.matchFrame.ne (m.carry.unique (hz.symm ▸ Carries.zero) h.1)
  obtain ⟨q,hq,⟨r⟩⟩ := b.covers _ (a.erase l e m.point) m.idem hp
  let f := Fintype.equivOfCardEq (same_size r.left r.image m.matchFrame (m.carry.trace h.1))
  refine ⟨q,hq,⟨P,Q,F.submatrix id f,m.carry,r,m.matchFrame.reindex f,?_,restrict_reindex m.unit f⟩⟩
  rw [Path.gram_reindex,m.fixes]

end Holant.Layout.Compression

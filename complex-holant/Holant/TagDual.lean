import Holant.TagControls
import Holant.ConjugateTrace

/-!
# Both ends of a residual wire

The physical trace bound is used in one orientation only. On the other
end the controlled family is conjugated, preserving its column support.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Replica Residual Reversed Tower

variable {A B D I : Type} {V : I → Type} {a : Bundle A} {d : Bundle D}
    {k k' : Subfield ℂ} {Γ Λ : Menu} {p : TagMap} {v : Values Λ}

theorem Replica.Coded.transpose [Fintype B] {F : B → Sq A} {L : Matrix B D ℂ}
    (h : Coded k Γ d L a F) : Coded k Γ d L a.dual (fun i => (F i)ᵀ) := by
  unfold Coded ConeFamily at *
  rw [Bundle.dual_dual]
  apply (h.perm (.prod (.refl _) (.comm _ _))).same
  intro i
  simp [readLabel,Matrix.sum_apply]

variable [Fintype A] [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)]
    {E : ∀ t, Matrix A (V t) ℂ}

theorem ControlTest.dual (h : ControlTest k Γ a E) (s : StableCones k Γ) :
    ControlTest k Γ a.dual (fun t => bar (E t)) := by
  intro D B _ _ _ _ _ d J L F l g u t
  have f : Coded k Γ d L a (fun i => bar (F i)) := by
    have e := (g.adjoint l s).transpose
    rw [Bundle.dual_dual] at e
    exact e
  have r (i : B) (j : I) :
      bar (restrictGate (bar (E j)) (F i)) = restrictGate (E j) (bar (F i)) := by
    rw [← bar.cut,bar.twice]
  have e (j : I) : JointRanges (fun i => restrictGate (E j) (bar (F i))) := by
    simpa only [r] using (u j).conjugate
  have ht := (h d J L _ l f e t).conjugate
  simpa only [← r,bar.twice] using ht

namespace Replica.TagLimit
variable [DecidableEq A] [∀ t, Nonempty (V t)] {c : Cuts A V} {Q : I → Sq A}
    [IsAlgClosed k] [ConjField k]

theorem dual_slot (h : TagLimit k Γ p Λ v (AlignedCuts a c E)) (hq : NoQ k Γ) (hg : Γ.over k)
    (q : AllReversed k Γ (p.lower a) Q)
    (t : AllReversed k Γ (p.lower a ⊙ₕ p.lower a) (double Q)) (e : CutBasis Q c)
    (s : StableCones k' (changed Λ v)) (f : ∀ i, Frame (E i)) :
    SlotControl k' (changed Λ v) a.dual (fun i => bar (E i)) := by
  have z := h.slot hq hg q t e s f
  refine ⟨s,h.square hq hg _,h.square hq hg _,ControlTest.dual z.one s,?_,fun i => (f i).conjugate⟩
  have hbar : (fun i => bar (E i) ⊗ₖ bar (E i)) = (fun i => bar (E i ⊗ₖ E i)) :=
    funext fun _ => (bar.tensor _ _).symm
  rw [hbar,← Bundle.dual_pair]
  intro D B _ _ _ _ _ d J L F l g u i
  exact ControlTest.dual z.two s d J L F l g u i

end Replica.TagLimit
end Holant

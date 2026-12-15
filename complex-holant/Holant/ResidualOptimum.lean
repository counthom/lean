import Holant.MarkedBound
import Holant.SupportedTest

/-!
# Both tests from a residual choice of levels

A pair is residual here if both of its dimensions are at most the
number of sectors. The control proof applies to every alphabet and
every common change of frame allowed by the joint presentation.
-/

open Matrix Module
noncomputable section
namespace Holant.Tower
open Classical Reversed Residual Replica

variable {Γ Δ : Menu} {A I B D : Type} [Fintype A] [DecidableEq A] [Fintype I]
  {a : Bundle A} {d : Bundle D} {k : Subfield ℂ}
  {P : I → Sq A} {S : Subalgebra ℂ (Sq A)} {H : Submodule ℂ (Sq (A × A))}

def AllReversed (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (P : I → Sq A) :=
  ∀ {V : I → Type} [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)] [∀ t, Nonempty (V t)]
    (c : Cuts A V), CutBasis P c →
  ∀ (D B : Type) [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Nonempty B]
    (d : Bundle D) (J : Matrix D B ℂ) (L : Matrix B D ℂ) (F G : B → Blocks V),
    L * J = 1 → Encoded k Γ d a c J L F G → ReversedTest F G

variable [IsAlgClosed k] [ConjField k]

theorem RankLimit.reversed {n : ℕ} (h : RankLimit k Γ a P n) (hn : n ≤ Fintype.card I)
    (p : Shown k Γ a P) (hg : Γ.over k) (hq : NoQ k Γ) : AllReversed k Γ a P := by
  intro V _ _ _ c e D B _ _ _ _ _ d J L F G hj hx
  exact (h.bound hn p e).reversed hq hg hj hx

theorem OptimalPair.tests (h : OptimalPair k Γ a S P H)
    (hs : finrank ℂ S ≤ Fintype.card I) (ht : finrank ℂ H ≤ Fintype.card I)
    (hg : Γ.over k) (hq : NoQ k Γ) :
    AllReversed k Γ a P ∧ AllReversed k Γ (a ⊙ₕ a) (double P) :=
  ⟨h.axis.limit.reversed hs h.axis.shown hg hq,
    h.limit.reversed ht (h.axis.shown.double hg) hg hq⟩

theorem optimum_or_reversed (hg : Γ.over k) (hq : NoQ k Γ) (h : Has k Γ a 1) :
    ∃ (Δ Ω : Menu) (T : Subalgebra ℂ (Sq A)) (I : Type) (_ : Fintype I) (_ : Nonempty I)
       (Q : I → Sq A) (K : Submodule ℂ (Sq (A × A))),
      Passage k Γ Δ ∧ LocalPair k Ω Δ a T Q K ∧ OptimalPair k Δ a T Q K ∧
      (Fintype.card I < finrank ℂ T ∨ Fintype.card I < finrank ℂ K ∨
        ∀ {Λ : Menu}, Extends k Δ Λ →
          AllReversed k Λ a Q ∧ AllReversed k Λ (a ⊙ₕ a) (double Q)) := by
  obtain ⟨Δ,Ω,T,I,f,u,Q,K,e,d,w⟩ := two_optima hg hq h
  refine ⟨Δ,Ω,T,I,f,u,Q,K,e,d,w,?_⟩
  rcases lt_or_ge (Fintype.card I) (finrank ℂ T) with hs|hs
  · exact Or.inl hs
  rcases lt_or_ge (Fintype.card I) (finrank ℂ K) with ht|ht
  · exact Or.inr (Or.inl ht)
  exact Or.inr (Or.inr fun r => (w.keep r).tests hs ht r.over
    ((hq.later e.reach).later r.reach))

end Holant.Tower

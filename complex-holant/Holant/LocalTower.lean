import Holant.ResidualOptimum

/-!
# The first three matched spaces in a fixed menu

Labels live in the enlarged menu, but the unlabelled matrices have
to lie in the operator span on the balanced list. This distinction
lets us use both physical separation and restoration of the labels.
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A I : Type} {a : Bundle A} [Fintype A] [Fintype I]
  {k : Subfield ℂ} {H : Submodule ℂ (Sq A)} {P : I → Sq A}

structure TopLayer (k : Subfield ℂ) (Ω Γ : Menu) (a : Bundle A) (P : I → Sq A)
    (H : Submodule ℂ (Sq A)) : Prop extends Marked k Γ a P H where
  visible : H ≤ operators k Ω a
  mult : Multiplicative H
  sound : Sound H
  greatest : ∀ K, Marked k Γ a P K → K ≤ operators k Ω a → K ≤ H

theorem TopLayer.unique {K : Submodule ℂ (Sq A)}
    (h : TopLayer k Ω Γ a P H) (f : Marked k Γ a P K)
    (g : K ≤ operators k Ω a) (hg : Γ.over k)
    (hl : RankLimit k Γ a P (finrank ℂ K)) : K = H := by
  apply Submodule.eq_of_le_of_finrank_le (h.greatest K f g)
  rw [← sound_rank h.sound]
  exact hl _ _ (.start hg) h.toMarked h.mult

variable [DecidableEq A] {S : Subalgebra ℂ (Sq A)}
  {K : Submodule ℂ (Sq (A × A))}

theorem Axis.marked (h : Axis k Γ a S P) : Marked k Γ a P S.toSubmodule := by
  refine ⟨⟨?_,h.optimal.showable⟩,fun i => (h.primitive i).mem,
    fun i => (h.primitive i).central⟩
  rw [h.total]
  exact ⟨S.one_mem,fun X _ => one_mul X,fun X _ => mul_one X⟩

variable [IsAlgClosed k] [ConjField k]

theorem top_exists (e : Extends k Ω Γ) (b : BalancedList Ω) (hq : NoQ k Γ)
    (s : Separated P) (h : Shown k Γ a P) (p : ∀ i, Has k Ω a (P i)) :
    ∃ H, TopLayer k Ω Γ a P H := by
  obtain ⟨H,⟨u,v⟩,m,l⟩ := local_maximum s h fun i => op_mem (p i)
  exact ⟨H,u,v,m,u.toLayer.balanced_sound m e hq (h.sum e.over) b v,
    fun K f g => l K ⟨f,g⟩⟩

theorem LocalPair.one (h : LocalPair k Ω Γ a S P K) (hq : NoQ k Γ) :
    TopLayer k Ω Γ a P S.toSubmodule := by
  obtain ⟨H,t⟩ := top_exists h.prior h.balance hq h.axis.separated h.axis.shown h.pin
  rwa [t.unique h.axis.marked h.first h.prior.over h.axis.limit]

theorem LocalPair.two (h : LocalPair k Ω Γ a S P K) (o : OptimalPair k Γ a S P K)
    (hq : NoQ k Γ) : TopLayer k Ω Γ (a ⊙ₕ a) (double P) K := by
  obtain ⟨H,t⟩ := top_exists h.prior h.balance hq h.axis.separated.double
    (h.axis.shown.double h.prior.over) (fun i => Draw.tensorMap (h.pin i) (h.pin i))
  rwa [t.unique o.level h.next h.prior.over o.limit]

def three (P : I → Sq A) (i : I) := P i ⊗ₖ double P i

theorem LocalPair.three (h : LocalPair k Ω Γ a S P K) (hq : NoQ k Γ) :
    ∃ L, TopLayer k Ω Γ (a ⊙ₕ a ⊙ₕ a) (three P) L := by
  obtain ⟨i,u,x⟩ := h.axis.shown
  have c := u.copies h.prior.over
  refine top_exists h.prior h.balance hq ?_ ⟨i,u,x.tensor (x.tensor x c) c⟩
    (fun j => Draw.tensorMap (h.pin j) (Draw.tensorMap (h.pin j) (h.pin j)))
  intro r s
  rw [Tower.three,Tower.three,← mul_kronecker_mul,h.axis.separated,h.axis.separated.double]
  split <;> simp

end Holant.Tower

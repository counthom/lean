import Holant.WireAlternative
import Holant.PassageLimit

/-!
# Retaining both optima across a whole passage

Restore the two families and their sector tests at a common limit.
The two original trace pairings were faithful, so transport preserves
their dimensions. The upper bounds still hold after every later passage.
-/

open Matrix Module
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Δ Ω Λ : Menu} {A I : Type} {a : Bundle A} [Fintype A] [DecidableEq A] [Fintype I]
  {k : Subfield ℂ} {P : I → Sq A} {S : Subalgebra ℂ (Sq A)}
  {H : Submodule ℂ (Sq (A × A))} {v : Values Γ}

theorem LocalPair.keep (h : LocalPair k Ω Γ a S P H) (e : Extends k Γ Δ) :
    LocalPair k Ω Δ a S P H :=
  ⟨h.toSecond.keep e,h.prior.trans e,h.balance,h.first,h.pin,h.next⟩

theorem OptimalPair.restore (h : OptimalPair k Γ a S P H) (hg : Γ.over k)
    (hv : inOrbitClosure Γ v) (e : Passage k Γ Ω) (u : changed Γ v ⊆ Ω) :
    ∃ (Δ : Menu) (T : Subalgebra ℂ (Sq A)) (Q : I → Sq A) (K : Submodule ℂ (Sq (A × A))),
      Extends k Ω Δ ∧ OptimalPair k Δ a T Q K ∧
      T.toSubmodule ≤ operators k (changed Γ v) a ∧ (∀ i, Has k (changed Γ v) a (Q i)) ∧
      K ≤ operators k (changed Γ v) (a ⊙ₕ a) := by
  have ho : (changed Γ v).over k := fun t ht => e.reach.over t (u ht)
  obtain ⟨Λ,K,b,f,t,y⟩ := h.level.family.restore hg hv ho u e.reach.over
  obtain ⟨Δ,T,Q,g,c,x,p,z⟩ := h.axis.restore hg hv ho (.trans e (.enlarge b))
    (List.Subset.trans u b.keep)
  have m := t.marked hv (fun i => (p i).kron (p i)) h.level (f.keep g)
  have s : Second k Δ a T Q K := ⟨c,m,t.mult hv h.closed⟩
  refine ⟨Δ,T,Q,K,b.trans g,⟨s,t.sound hv h.sound,?_⟩,x,z,y⟩
  rw [← t.finrank hv h.sound]
  exact fun _ _ _ _ r => h.cap _ _ _ _ (e.trans (.trans (.enlarge (b.trans g)) r))

def Chosen (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : Prop :=
  ∃ (S : Subalgebra ℂ (Sq A)) (I : Type) (_ : Fintype I) (_ : Nonempty I) (P : I → Sq A)
    (H : Submodule ℂ (Sq (A × A))), OptimalPair k Γ a S P H

def Joint (k : Subfield ℂ) (Ω Γ : Menu) (a : Bundle A) : Prop :=
  ∃ (S : Subalgebra ℂ (Sq A)) (I : Type) (_ : Fintype I) (_ : Nonempty I) (P : I → Sq A)
    (H : Submodule ℂ (Sq (A × A))), LocalPair k Ω Γ a S P H ∧ OptimalPair k Γ a S P H

theorem Chosen.keep (h : Chosen k Γ a) (e : Extends k Γ Δ) : Chosen k Δ a := by
  obtain ⟨S,I,f,n,P,H,u⟩ := h
  exact ⟨S,I,f,n,P,H,u.keep e⟩

theorem Joint.keep (h : Joint k Ω Γ a) (e : Extends k Γ Δ) : Joint k Ω Δ a := by
  obtain ⟨S,I,f,n,P,H,u,v⟩ := h
  exact ⟨S,I,f,n,P,H,u.keep e,v.keep e⟩

theorem Chosen.later (h : Chosen k Γ a) (hg : Γ.over k) (e : Passage k Γ Ω) :
    ∃ Δ, Extends k Ω Δ ∧ Chosen k Δ a := by
  obtain ⟨S,I,f,n,P,H,u⟩ := h
  obtain ⟨v,hv,m⟩ := e.limit
  obtain ⟨Δ,T,Q,K,g,z,_⟩ := u.restore hg hv e m
  exact ⟨Δ,g,T,I,f,n,Q,K,z⟩

theorem Chosen.balance (h : Chosen k Γ a) (hg : Γ.over k) (hv : inOrbitClosure Γ v)
    (ho : (changed Γ v).over k) (hb : BalancedList (changed Γ v))
    (e : Extends k (changed Γ v) Ω) :
    ∃ Δ, Extends k Ω Δ ∧ Joint k (changed Γ v) Δ a := by
  obtain ⟨S,I,f,n,P,H,u⟩ := h
  obtain ⟨Δ,T,Q,K,g,z,x,p,y⟩ := u.restore hg hv (.trans (.reduce hg v hv ho hb)
    (.enlarge e)) e.keep
  exact ⟨Δ,g,T,I,f,n,Q,K,⟨z.toSecond,e.trans g,hb,x,p,y⟩,z⟩

theorem Joint.alternative [IsAlgClosed k] [ConjField k] (h : Joint k Ω Γ a)
    (hq : NoQ k Γ) : Alternative k Γ a := by
  obtain ⟨_,_,_,_,_,_,u,v⟩ := h
  exact u.alternative v hq

end Holant.Tower

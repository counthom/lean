import Holant.MarkedLayer

/-!
# Maximizing the trace rank at two copies

The first algebra and the two-copy family are transported through the
same simultaneous reduction. Their labels can be restored in either
order. We retain the first optimum and minimize no separate quantity
on the individual blocks.
-/

open Matrix Module
open scoped Kronecker Pointwise
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Δ Ω : Menu} {A I : Type} {a : Bundle A} [Fintype A] [DecidableEq A]
  [Fintype I] {k : Subfield ℂ} {H K : Submodule ℂ (Sq (A × A))}
  {P Q : I → Sq A} {S : Subalgebra ℂ (Sq A)}

structure Second (k : Subfield ℂ) (Γ : Menu) (a : Bundle A)
    (S : Subalgebra ℂ (Sq A)) (P : I → Sq A) (H : Submodule ℂ (Sq (A × A))) :
    Prop where
  axis : Axis k Γ a S P
  level : Marked k Γ (a ⊙ₕ a) (double P) H
  closed : Multiplicative H

theorem Second.keep (h : Second k Γ a S P H) (e : Extends k Γ Δ) : Second k Δ a S P H :=
  ⟨h.axis.keep e,h.level.keep e,h.closed⟩

theorem Axis.second (h : Axis k Γ a S P) (hg : Γ.over k) :
    ∃ H, Second k Γ a S P H ∧ ∀ K, Marked k Γ (a ⊙ₕ a) (double P) K → K ≤ H := by
  obtain ⟨H,m,u,v⟩ := largest (R := Marked k Γ (a ⊙ₕ a) (double P))
    ⟨_,(h.shown.double hg).marked h.separated.double⟩ (fun _ z => z.toLayer)
    (fun _ _ z w => z.mul w)
  exact ⟨H,⟨h,m,u⟩,v⟩

def SecondCap (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (I : Type) [Fintype I] (n : ℕ) :=
  ∀ (Δ : Menu) (T : Subalgebra ℂ (Sq A)) (Q : I → Sq A) (K : Submodule ℂ (Sq (A × A))),
    Passage k Γ Δ → Second k Δ a T Q K → finrank ℂ (form K).range ≤ n

structure OptimalPair (k : Subfield ℂ) (Γ : Menu) (a : Bundle A)
    (S : Subalgebra ℂ (Sq A)) (P : I → Sq A) (H : Submodule ℂ (Sq (A × A))) :
    Prop extends Second k Γ a S P H where
  sound : Sound H
  cap : SecondCap k Γ a I (finrank ℂ H)

theorem OptimalPair.keep (h : OptimalPair k Γ a S P H) (e : Extends k Γ Δ) :
    OptimalPair k Δ a S P H :=
  ⟨h.toSecond.keep e,h.sound,fun _ _ _ _ f => h.cap _ _ _ _ (.trans (.enlarge e) f)⟩

structure LocalPair (k : Subfield ℂ) (Ω Γ : Menu) (a : Bundle A)
    (S : Subalgebra ℂ (Sq A)) (P : I → Sq A) (H : Submodule ℂ (Sq (A × A))) :
    Prop extends Second k Γ a S P H where
  prior : Extends k Ω Γ
  balance : BalancedList Ω
  first : S.toSubmodule ≤ operators k Ω a
  pin : ∀ i, Has k Ω a (P i)
  next : H ≤ operators k Ω (a ⊙ₕ a)

variable [IsAlgClosed k] [ConjField k]

theorem LocalPair.faithful (h : LocalPair k Ω Γ a S P H) (hq : NoQ k Γ) : Sound H :=
  h.level.toLayer.balanced_sound h.closed h.prior hq
    ((h.axis.shown.double h.prior.over).sum h.prior.over) h.balance h.next

theorem Second.reduce (h : Second k Γ a S P H) (hg : Γ.over k) :
    ∃ (Δ Ω : Menu) (T : Subalgebra ℂ (Sq A)) (Q : I → Sq A) (K : Submodule ℂ (Sq (A × A))),
      Passage k Γ Δ ∧ LocalPair k Ω Δ a T Q K ∧ finrank ℂ (form H).range ≤ finrank ℂ K := by
  obtain ⟨v,hv,ho,hb⟩ := balanced_representative hg
  obtain ⟨Λ,K,e,f,t,u⟩ := h.level.family.reduce hg hv ho (.start ho)
  obtain ⟨Δ,T,Q,g,b,x,p,y⟩ := h.axis.reduce hg hv ho hb e
  have hh := t.marked hv (fun i => (p i).kron (p i)) h.level (f.keep g)
  exact ⟨Δ,_,T,Q,K,.trans (.reduce hg v hv ho hb) (.enlarge (e.trans g)),
    ⟨⟨b,hh,t.mult hv h.closed⟩,e.trans g,hb,x,y,u⟩,t.rank hv⟩

theorem second_optimum (h : Axis k Γ a S P) (hg : Γ.over k) (hq : NoQ k Γ) :
    ∃ (Δ Ω : Menu) (T : Subalgebra ℂ (Sq A)) (Q : I → Sq A) (K : Submodule ℂ (Sq (A × A))),
      Passage k Γ Δ ∧ LocalPair k Ω Δ a T Q K ∧ OptimalPair k Δ a T Q K := by
  let R (K : Submodule ℂ (Sq (A × A))) :=
    ∃ (Δ Ω : Menu) (T : Subalgebra ℂ (Sq A)) (Q : I → Sq A),
      Passage k Γ Δ ∧ LocalPair k Ω Δ a T Q K
  have hn : ∃ K, R K := by
    obtain ⟨_,s,_⟩ := h.second hg
    obtain ⟨Δ,Ω,T,Q,K,e,u,_⟩ := s.reduce hg
    exact ⟨K,Δ,Ω,T,Q,e,u⟩
  obtain ⟨K,⟨Δ,Ω,T,Q,e,d⟩,hm⟩ := max_dim hn
  refine ⟨Δ,Ω,T,Q,K,e,d,d.toSecond,d.faithful (hq.later e.reach),?_⟩
  intro Λ T' Q' H' f w
  obtain ⟨Later,Ω',T'',Q'',K',j,z,le⟩ := w.reduce f.reach.over
  exact le.trans (hm _ ⟨Later,Ω',T'',Q'',e.trans (f.trans j),z⟩)

theorem two_optima (hg : Γ.over k) (hq : NoQ k Γ) (h : Has k Γ a 1) :
    ∃ (Δ Ω : Menu) (T : Subalgebra ℂ (Sq A)) (I : Type) (_ : Fintype I) (_ : Nonempty I)
       (Q : I → Sq A) (K : Submodule ℂ (Sq (A × A))),
      Passage k Γ Δ ∧ LocalPair k Ω Δ a T Q K ∧ OptimalPair k Δ a T Q K := by
  obtain ⟨Λ,S,I,f,u,P,e,s⟩ := select_axis hg hq h
  obtain ⟨Δ,Ω,T,Q,K,g,d,o⟩ := second_optimum s e.reach.over (hq.later e.reach)
  exact ⟨Δ,Ω,T,I,f,u,Q,K,e.trans g,d,o⟩

end Holant.Tower

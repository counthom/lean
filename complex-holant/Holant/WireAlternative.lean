import Holant.FullLegs

/-!
# The matched alternative for one physical wire

The split includes the actual names and the strict decrease in both
dimensions. The measurement input is exposed in the current menu.
In the remaining case the trace tests persist on both levels in every
further enlargement.
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A I : Type} {a : Bundle A} [Fintype A] [DecidableEq A] [Fintype I]
  {k : Subfield ℂ} {P : I → Sq A} {S : Subalgebra ℂ (Sq A)}
  {H : Submodule ℂ (Sq (A × A))}

def Splittable (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : Prop :=
  ∃ (B : Subalgebra ℂ (Sq A)) (d : MatrixSystem B), Nonempty (Split k Γ a d) ∧
    Fintype.card (Unfold.Left d.parts) < Fintype.card A ∧
    Fintype.card (Unfold.Right d.parts) < Fintype.card A

def ResidualWire (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (P : I → Sq A),
    Shown k Γ a P ∧ Separated P ∧ (∀ i, P i ≠ 0) ∧ ∑ i, P i = 1 ∧
    ∀ {Δ}, Extends k Γ Δ → AllReversed k Δ a P ∧ AllReversed k Δ (a ⊙ₕ a) (double P)

def Alternative (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : Prop :=
  Splittable k Γ a ∨ ExposedPair k Γ a ∨ ResidualWire k Γ a

variable [IsAlgClosed k] [ConjField k]

theorem LocalPair.alternative [Nonempty I] (h : LocalPair k Ω Γ a S P H)
    (o : OptimalPair k Γ a S P H) (hq : NoQ k Γ) : Alternative k Γ a := by
  obtain ⟨L,hL⟩ := h.levels o hq
  obtain ⟨B,d,v⟩ := hL.legs
  have g := h.prior.over
  have m := v.common h.axis g d
  by_cases hu : ∃ x, 1 < Fintype.card (d.parts.U x)
  · by_cases hw : ∃ x, 1 < Fintype.card (d.parts.W x)
    · exact Or.inl ⟨B,d,d.split g v.projection v.available,d.smaller hu hw⟩
    push Not at hw
    exact Or.inr (Or.inl (hL.exposed (hL.measured (v.exchange hL (m.full hw)))))
  push Not at hu
  obtain ⟨s,t⟩ := v.scalar_bounds hL (m.small hu)
  exact Or.inr (Or.inr ⟨I,inferInstance,inferInstance,P,h.axis.shown,h.axis.separated,
    fun i => (h.axis.primitive i).nonzero,h.axis.total,
    fun e => (o.keep e).tests s t e.over (hq.later e.reach)⟩)

theorem wire_alternative (hg : Γ.over k) (hq : NoQ k Γ) (id : Has k Γ a 1) :
    ∃ Δ, Passage k Γ Δ ∧ Alternative k Δ a := by
  obtain ⟨Δ,Ω,T,I,f,n,Q,H,e,h,o⟩ := two_optima hg hq id
  exact ⟨Δ,e,h.alternative o (hq.later e.reach)⟩

end Holant.Tower

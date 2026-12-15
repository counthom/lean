import Holant.TransferSectors

/-!
# Keeping the first optimum and its sector labels during later choices
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Measurement Replica

variable {Γ Δ Ω : Menu} {v : Values Γ} {A I : Type} {a : Bundle A}
  [Fintype A] [DecidableEq A] [Fintype I] {k : Subfield ℂ}
  {S : Subalgebra ℂ (Sq A)} {P Q : I → Sq A}

def Shown (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (P : I → Sq A) :=
  ∃ i : Bundle I, Alphabet k Γ i ∧ Exposed k Γ i a P

structure Axis (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (S : Subalgebra ℂ (Sq A))
    (P : I → Sq A) : Prop where
  optimal : Optimum k Γ a S
  shown : Shown k Γ a P
  primitive : ∀ i, Sector S (P i)
  off : ∀ i j, i ≠ j → P i * P j = 0
  total : ∑ i, P i = 1

omit [Fintype A] [DecidableEq A] [Fintype I] in
theorem Shown.keep (h : Shown k Γ a P) (e : Extends k Γ Δ) : Shown k Δ a P := by
  obtain ⟨i,u,x⟩ := h
  exact ⟨i,u.keep e,x.keep e⟩

theorem Axis.keep (h : Axis k Γ a S P) (e : Extends k Γ Δ) : Axis k Δ a S P :=
  ⟨h.optimal.keep e,h.shown.keep e,h.primitive,h.off,h.total⟩

omit [Fintype A] [DecidableEq A] in
theorem Shown.gate (h : Shown k Γ a P) (hg : Γ.over k) (t : I) : Has k Γ a (P t) := by
  obtain ⟨i,u,x⟩ := h
  exact x.pin (u.copies hg) t

theorem select_axis [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (h : Has k Γ a 1) :
    ∃ (Δ : Menu) (S : Subalgebra ℂ (Sq A)) (I : Type) (_ : Fintype I) (_ : Nonempty I)
      (P : I → Sq A), Passage k Γ Δ ∧ Axis k Δ a S P := by
  obtain ⟨Δ,S,d,n,u,e,t,_,_,l⟩ := first_optimum hg hq h
  refine ⟨Δ,S,d.X,_,u,d.central,e,t,⟨label _ n,l.alphabet,l.controlDraw true⟩,
    d.central_sector,?_,d.total⟩
  intro i j hi
  rw [d.central_mul,ite_eq_right hi]

theorem Axis.restore (h : Axis k Γ a S P) (hg : Γ.over k)
    (hv : inOrbitClosure Γ v) (ho : (changed Γ v).over k)
    (e₀ : Passage k Γ Ω) (u : changed Γ v ⊆ Ω) :
    ∃ (Δ : Menu) (T : Subalgebra ℂ (Sq A)) (Q : I → Sq A),
      Extends k Ω Δ ∧ Axis k Δ a T Q ∧
      T.toSubmodule ≤ operators k (changed Γ v) a ∧
      (∀ i, Carries Γ v a (P i) (Q i)) ∧ ∀ i, Has k (changed Γ v) a (Q i) := by
  have hh : Family k Γ a S.toSubmodule := h.optimal.showable
  obtain ⟨Λ,K,e,f,t,g⟩ := hh.restore hg hv ho u e₀.reach.over
  obtain ⟨T,ht⟩ := t.algebra hv
  subst K
  obtain ⟨i,hi,hx⟩ := h.shown
  obtain ⟨Δ,j,r,w⟩ := restore_from hi hv ho (List.Subset.trans u e.keep) e.over
  obtain ⟨Q,hQ,hc,hp⟩ := w.exposed hv hg hi hx
  have d : Passage k Γ Δ := .trans e₀ (.enlarge (e.trans r))
  refine ⟨Δ,T,Q,e.trans r,⟨t.optimum hv h.optimal d (f.keep r),
    ⟨j,w.alphabet hv hi,hQ⟩,fun l => t.sector hv h.optimal.faithful (h.primitive l) (hc l),
    ?_,?_⟩,g,hc,hp⟩
  · intro l m hne
    have hh := (hc l).mul (hc m)
    rw [h.off l m hne] at hh
    exact hh.unique .zero hv
  have hh := Carries.total hc
  rw [h.total] at hh
  exact hh.unique .one hv

theorem Axis.reduce (h : Axis k Γ a S P) (hg : Γ.over k)
    (hv : inOrbitClosure Γ v) (ho : (changed Γ v).over k)
    (hb : BalancedList (changed Γ v)) (u : Extends k (changed Γ v) Ω) :
    ∃ (Δ : Menu) (T : Subalgebra ℂ (Sq A)) (Q : I → Sq A),
      Extends k Ω Δ ∧ Axis k Δ a T Q ∧
      T.toSubmodule ≤ operators k (changed Γ v) a ∧
      (∀ i, Carries Γ v a (P i) (Q i)) ∧ ∀ i, Has k (changed Γ v) a (Q i) :=
  h.restore hg hv ho (.trans (.reduce hg v hv ho hb) (.enlarge u)) u.keep

omit [DecidableEq A] in
theorem Axis.map_agreement (h : ∀ i, Carries Γ v a (P i) (Q i)) :
    Carries Γ v (a ⊙ₕ a) (agreement P) (agreement Q) :=
  Carries.total fun i => (h i).kron (h i)

end Holant.Tower

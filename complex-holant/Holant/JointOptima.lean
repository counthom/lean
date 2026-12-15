import Holant.RetainOptima

/-!
# The matched choices on a finite list of physical wires

Successive maxima are compatible. All final tests can be performed
on one balanced representative, and all required measurement types
use the same number of copies and the same orientation.
-/

open Matrix Module
noncomputable section
namespace Holant
open Classical Replica Measurement

theorem Replica.Passage.identity {k : Subfield ℂ} {Γ Δ : Menu} {A : Type}
    [Fintype A] [DecidableEq A] {a : Bundle A} (e : Passage k Γ Δ) (h : Has k Γ a 1) :
    Has k Δ a 1 := by
  obtain ⟨v,hv,m⟩ := e.limit
  obtain ⟨Y,u,y⟩ := carried_has h v
  rw [u.unique .one hv] at y
  exact Draw.mono m y

namespace Tower

variable {Γ Δ Ω : Menu} {A T : Type} {a : Bundle A} [Fintype A] [DecidableEq A]
  {k : Subfield ℂ} {W : T → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  {w : ∀ i, Bundle (W i)}

theorem ResidualWire.keep (h : ResidualWire k Γ a) (e : Extends k Γ Δ) :
    ResidualWire k Δ a := by
  obtain ⟨I,f,n,P,s,p,t,u,v⟩ := h
  exact ⟨I,f,n,P,s.keep e,p,t,u,fun g => v (e.trans g)⟩

variable [IsAlgClosed k] [ConjField k]

theorem select_list (hg : Γ.over k) (hq : NoQ k Γ) (id : ∀ i, Has k Γ (w i) 1)
    (s : Finset T) : ∃ Δ, Passage k Γ Δ ∧ ∀ i ∈ s, Chosen k Δ (w i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Γ,.enlarge (.start hg),by simp⟩
  | @insert i t _ ih =>
    obtain ⟨Ω,e,u⟩ := ih
    obtain ⟨Λ,_,S,I,f,n,P,H,g,_,o⟩ :=
      two_optima e.reach.over (hq.later e.reach) (e.identity (id i))
    have step (j : ↥t) {Θ} (y : Extends k Λ Θ) :
        ∃ Δ, Extends k Θ Δ ∧ Chosen k Δ (w j) :=
      (u j j.property).later e.reach.over (g.trans (.enlarge y))
    obtain ⟨Δ,r,d⟩ := finite_extensions g.reach.over (fun j : ↥t => fun Θ => Chosen k Θ (w j))
      (fun _ _ _ a b => a.keep b) step
    refine ⟨Δ,e.trans (g.trans (.enlarge r)),?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|b
    · exact ⟨S,I,f,n,P,H,o.keep r⟩
    exact d ⟨l,b⟩

variable [Fintype T]

theorem joint_optima (hg : Γ.over k) (hq : NoQ k Γ) (id : ∀ i, Has k Γ (w i) 1) :
    ∃ Δ Ω, Passage k Γ Δ ∧ BalancedList Ω ∧ Extends k Ω Δ ∧ ∀ i, Joint k Ω Δ (w i) := by
  obtain ⟨Λ,g,z⟩ := select_list hg hq id Finset.univ
  obtain ⟨v,hv,ho,hb⟩ := balanced_representative g.reach.over
  obtain ⟨Δ,e,p⟩ := finite_extensions ho (fun i Θ => Joint k (changed Λ v) Θ (w i))
    (fun _ _ _ a b => a.keep b)
    (fun i _ r => (z i (Finset.mem_univ _)).balance g.reach.over hv ho hb r)
  exact ⟨Δ,_,g.trans (.trans (.reduce g.reach.over v hv ho hb) (.enlarge e)),hb,e,p⟩

theorem alternatives (hg : Γ.over k) (hq : NoQ k Γ) (id : ∀ i, Has k Γ (w i) 1) :
    ∃ Δ, Passage k Γ Δ ∧ ∀ i, Alternative k Δ (w i) := by
  obtain ⟨Δ,_,e,_,_,p⟩ := joint_optima hg hq id
  exact ⟨Δ,e,fun i => (p i).alternative (hq.later e.reach)⟩

def Finished (k : Subfield ℂ) (Γ : Menu) (w : ∀ i : T, Bundle (W i)) : Prop :=
  ∃ (N : ℕ) (_ : Nonempty (Index (2 * N)))
    (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ),
    0 < N ∧ Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧
    IntegerRows (2 * N) v ∧ ∀ i, Measured k Γ (w i) v ∨ ResidualWire k Γ (w i)

theorem finish (h : ∀ i, ExposedPair k Γ (w i) ∨ ResidualWire k Γ (w i))
    (hg : Γ.over k) (hq : NoQ k Γ) :
    ∃ Δ, Extends k Γ Δ ∧ Finished k Δ w := by
  let J := {i : T // ExposedPair k Γ (w i)}
  obtain ⟨N,f,v,Δ,p,u,z,r,d⟩ :=
    measure_exposed_pairs (w := fun i : J => w i) (fun i => i.property) hg hq
  refine ⟨Δ,r,N,f,v,p,u,z,fun i => ?_⟩
  rcases h i with a|b
  · exact Or.inl (d ⟨i,a⟩)
  exact Or.inr (b.keep r)

theorem split_or_finish (hg : Γ.over k) (hq : NoQ k Γ) (id : ∀ i, Has k Γ (w i) 1) :
    ∃ Δ, Passage k Γ Δ ∧ ((∃ i, Splittable k Δ (w i)) ∨ Finished k Δ w) := by
  obtain ⟨Λ,e,h⟩ := alternatives hg hq id
  by_cases b : ∃ i, Splittable k Λ (w i)
  · exact ⟨Λ,e,Or.inl b⟩
  obtain ⟨Δ,r,d⟩ := finish (w := w) (fun i => (h i).resolve_left (fun g => b ⟨i,g⟩))
    e.reach.over (hq.later e.reach)
  exact ⟨Δ,e.trans (.enlarge r),Or.inr d⟩

end Tower
end Holant

import Holant.Resolution
import Holant.Criterion

/-!
# Resolution theorem for a finite set of signatures

A common limit of the original set, evaluated in all assignments of
variances, is part of the final menu. Every closed evaluation is
unchanged. The input wire is a retract of a product of the terminal
types, by actual converters in this same menu.
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Replica Measurement

namespace Tower

variable {Γ Δ : Menu} {k : Subfield ℂ} {A J : Type} [Fintype A] [DecidableEq A]
  [Fintype J] [DecidableEq J] [Nonempty J] {a : Bundle A} {v : J → J ⊕ J → ℤ}

inductive Leaves (k : Subfield ℂ) (Γ : Menu) (v : J → J ⊕ J → ℤ) : Port → Prop
  | residual {p : Port} (h : ResidualWire k Γ p.wire) : Leaves k Γ v p
  | measured {p : Port} (h : Measured k Γ p.wire v) : Leaves k Γ v p
  | pair {p q : Port} (left : Leaves k Γ v p) (right : Leaves k Γ v q) :
      Leaves k Γ v (port (p.wire ⊙ₕ q.wire))

def Conversions (k : Subfield ℂ) (Γ : Menu) (p q : Port) : Prop :=
  ∃ (R : Matrix p.ι q.ι ℂ) (J : Matrix q.ι p.ι ℂ),
    HasMap k Γ p.wire q.wire R ∧ HasMap k Γ q.wire p.wire J ∧ R * J = 1

theorem Conversions.refl {p : Port} (h : Has k Γ p.wire 1) : Conversions k Γ p p :=
  ⟨1,1,h,h,Matrix.one_mul _⟩

theorem Conversions.compose {p q r} (h : Conversions k Γ p q) (g : Conversions k Γ q r) :
    Conversions k Γ p r := by
  obtain ⟨R,J,a,b,e⟩ := h
  obtain ⟨S,T,c,d,f⟩ := g
  exact ⟨_,_,a.mul c,d.mul b,by rw [Matrix.mul_assoc,← Matrix.mul_assoc S T,f,Matrix.one_mul,e]⟩

theorem Conversions.pair {p q r s} (h : Conversions k Γ p q) (g : Conversions k Γ r s) :
    Conversions k Γ (port (p.wire ⊙ₕ r.wire)) (port (q.wire ⊙ₕ s.wire)) := by
  obtain ⟨R,J,a,b,e⟩ := h
  obtain ⟨S,T,c,d,f⟩ := g
  refine ⟨_,_,Draw.tensorMap a c,Draw.tensorMap b d,?_⟩
  change (R ⊗ₖ S) * (J ⊗ₖ T) = (1 : Sq (p.ι × r.ι))
  rw [← mul_kronecker_mul,e,f,one_kronecker_one]

theorem Resolved.flatten {p} (h : Resolved k Γ v p) (hg : Γ.over k)
    (u : Has k Γ p.wire 1) : ∃ q, Leaves k Γ v q ∧ Conversions k Γ p q := by
  induction h with
  | residual r => exact ⟨_,.residual r,.refl u⟩
  | measured m => exact ⟨_,.measured m,.refl u⟩
  | @split p b c _ _ g _ _ l r =>
    obtain ⟨x,y⟩ := g.identities hg
    obtain ⟨q,hq,bq⟩ := l x
    obtain ⟨w,hw,cw⟩ := r y
    obtain ⟨_,_,_,_,_,_,R,J,_,_,_,_,_,m,n,e,_⟩ := g
    have d : Conversions k Γ p (port (b.wire ⊙ₕ c.wire)) := ⟨R,J,m,n,e⟩
    exact ⟨_,.pair hq hw,d.compose (bq.pair cw)⟩

def Decomposition (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : Prop :=
  ∃ (v : Values Γ) (Δ : Menu), inOrbitClosure Γ v ∧ SameClosed k Γ v ∧
    changed Γ v ⊆ Δ ∧ Passage k Γ Δ ∧ NoQ k Δ ∧
    ∃ (N : ℕ) (_ : Nonempty (Index (2 * N)))
      (z : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ),
      0 < N ∧ Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧
      IntegerRows (2 * N) z ∧ Resolved k Δ z (port a) ∧
      ∃ q, Leaves k Δ z q ∧ Conversions k Δ (port a) q

theorem decompose [IsAlgClosed k] [ConjField k] (hg : Γ.over k)
    (hq : NoQ k Γ) (u : Has k Γ a 1) : Decomposition k Γ a := by
  have hr : Ready k Γ [port a] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact u
  obtain ⟨Δ,e,N,f,z,p,d,r,h⟩ := resolve_list _ hg hq hr
  obtain ⟨v,hv,m⟩ := e.limit
  have t := h (port a) List.mem_cons_self
  exact ⟨v,Δ,hv,preserve_closed k hv,m,e,hq.later e.reach,N,f,z,p,d,r,t,
    t.flatten e.reach.over (e.identity u)⟩

end Tower

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {k : Subfield ℂ}

omit [DecidableEq I] in
theorem input_used (F : Finset (Signature I)) {f} (h : f ∈ F) (e : f.arity ≠ 0) :
    (Signature.initial F).uses I 0 := by
  refine ⟨_,Signature.mem_initial h (fun _ => true),?_⟩
  change (signed I 0 f.arity (fun _ => true)).uses I 0
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero e
  rw [hn,signed]
  exact Or.inl ⟨rfl,rfl⟩

/-- Only sets of nullary signatures can omit the input wire. -/
theorem resolve_signatures [IsAlgClosed k] [ConjField k] (F : Finset (Signature I))
    (hf : ∀ f ∈ F, ∀ i, f.value i ∈ k) (hq : NoQ k (Signature.initial F)) :
    (∀ f ∈ F, f.arity = 0) ∨
      Tower.Decomposition k (Signature.initial F) (Bundle.atom I 0 true) := by
  by_cases h : ∀ f ∈ F, f.arity = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨f,h,e⟩ := h
  exact Or.inr (Tower.decompose (Signature.initial_over hf) hq
    (Draw.wire 0 true (input_used F h e)))

end Holant

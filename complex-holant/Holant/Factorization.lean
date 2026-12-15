import Holant.JointOptima

/-!
# Retaining a factorization after later changes of basis

A parent wire is a retract of the product of the two new ones. The
reverse product is exactly the projection onto their matched sectors.
The two tests of these sectors are exposed on a common alphabet.
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Δ Ω : Menu} {A B C I : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C}
  {i : Bundle I} [Fintype A] [Fintype B] [Fintype C] [Fintype I] {k : Subfield ℂ}
  {v : Values Γ} {R R' : Matrix A B ℂ} {J J' : Matrix B A ℂ}

def RectCarries (Γ : Menu) (v : Values Γ) (a : Bundle A) (b : Bundle B) (R R' : Matrix A B ℂ) :=
  ∃ F : Values Γ → Matrix A B ℂ, PolyMatrix (coords Γ) F ∧ F v = R' ∧
    ∀ g, F (moved Γ g) = g.matrix a * R * (g.matrix b.dual)ᵀ

theorem carry_rect (w : HasMap k Γ a b R) (v : Values Γ) :
    ∃ R', RectCarries Γ v a b R R' ∧ HasMap k (changed Γ v) a b R' := by
  obtain ⟨F,hF,he⟩ := source_replay w
  let G (u : Values Γ) := of fun r s => F u (r,s)
  refine ⟨G v,⟨G,fun r s => hF.poly (r,s),rfl,fun g => ?_⟩,hF.draw v⟩
  ext r s
  have hh := hF.equiv g
  rw [he] at hh
  exact congrFun (hh.trans (g.mat _ _ R)) (r,s)

theorem RectCarries.close [DecidableEq B] (h : RectCarries Γ v a b R R')
    (g : RectCarries Γ v b a J J') : Carries Γ v a (R * J) (R' * J') := by
  obtain ⟨F,hF,rfl,e⟩ := h
  obtain ⟨G,hG,rfl,t⟩ := g
  refine ⟨_,hF.mul hG,rfl,fun s => ?_⟩
  simp only [e,t,Matrix.mul_assoc,← Matrix.mul_assoc (s.matrix b.dual)ᵀ (s.matrix b),
    s.cancel,Matrix.one_mul]

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

structure Partition (P : I → Sq A) : Prop where
  sep : Separated P
  ne : ∀ i, P i ≠ 0
  total : ∑ i, P i = 1

theorem Partition.carry {P Q : I → Sq A} (p : Partition P) (hv : inOrbitClosure Γ v)
    (e : ∀ i, Carries Γ v a (P i) (Q i)) : Partition Q := by
  have he (i j) : Q i * Q j = if i = j then Q i else 0 := by
    have hh := (e i).mul (e j)
    by_cases h : i = j
    · subst j
      rw [p.sep.idem] at hh
      rw [ite_eq_left rfl]
      exact hh.unique (e i) hv
    rw [p.sep,ite_eq_right h] at hh
    rw [ite_eq_right h]
    exact hh.unique .zero hv
  refine ⟨he,?_,?_⟩
  · intro j hz
    have ht := (e j).trace hv
    rw [hz,trace_zero] at ht
    exact idempotent_trace_ne (p.sep.idem _) (p.ne j) ht.symm
  have ht := Carries.total e
  rw [p.total] at ht
  exact ht.unique .one hv

def Factorization (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (b : Bundle B)
    (c : Bundle C) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (i : Bundle I)
    (P : I → Sq B) (Q : I → Sq C) (R : Matrix A (B × C) ℂ) (J : Matrix (B × C) A ℂ),
    Alphabet k Γ i ∧ Exposed k Γ i b P ∧ Exposed k Γ i c Q ∧
    Partition P ∧ Partition Q ∧ HasMap k Γ a (b ⊙ₕ c) R ∧ HasMap k Γ (b ⊙ₕ c) a J ∧
    R * J = 1 ∧ J * R = ∑ t, P t ⊗ₖ Q t

theorem Factorization.keep (h : Factorization k Γ a b c) (e : Extends k Γ Δ) :
    Factorization k Δ a b c := by
  obtain ⟨I,f,n,i,P,Q,R,J,s,x,y,p,q,r,j,u,t⟩ := h
  exact ⟨I,f,n,i,P,Q,R,J,s.keep e,x.keep e,y.keep e,p,q,r.keep e,j.keep e,u,t⟩

theorem Factorization.identities (h : Factorization k Γ a b c) (hg : Γ.over k) :
    Has k Γ b 1 ∧ Has k Γ c 1 := by
  obtain ⟨I,f,n,i,P,Q,R,J,s,x,y,p,q,_⟩ := h
  rw [← p.total,← q.total]
  exact ⟨x.sum (s.copies hg),y.sum (s.copies hg)⟩

theorem Factorization.later (h : Factorization k Γ a b c) (hg : Γ.over k)
    (e : Passage k Γ Ω) : ∃ Δ, Extends k Ω Δ ∧ Factorization k Δ a b c := by
  obtain ⟨I,f,n,i,P,Q,R,J,s,x,y,p,q,r,j,u,t⟩ := h
  obtain ⟨v,hv,m⟩ := e.limit
  have ho : (changed Γ v).over k := fun z hz => e.reach.over z (m hz)
  obtain ⟨Δ,l,d,z⟩ := restore_from s hv ho m e.reach.over
  obtain ⟨P',x',xp,_⟩ := z.exposed hv hg s x
  obtain ⟨Q',y',yp,_⟩ := z.exposed hv hg s y
  obtain ⟨R',hr,r'⟩ := carry_rect r v
  obtain ⟨J',hj,j'⟩ := carry_rect j v
  have rj := hr.close hj
  have jr := hj.close hr
  rw [u] at rj
  rw [t] at jr
  have w := List.Subset.trans m d.keep
  exact ⟨Δ,d,I,f,n,l,P',Q',R',J',z.alphabet hv s,x',y',p.carry hv xp,q.carry hv yp,
    Draw.mono w r',Draw.mono w j',rj.unique .one hv,
    jr.unique (.total fun i => (xp i).kron (yp i)) hv⟩

end Holant.Tower

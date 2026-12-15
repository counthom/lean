import Holant.Axis

/-!
# Matched sectors and their maximal supported families

The sum of the idempotents is the identity of the layer. The separate
idempotents lie in the same span and commute with it.
-/

open Matrix Module
open scoped Kronecker Pointwise
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Δ : Menu} {A I : Type} {a : Bundle A} [Fintype A] [Fintype I]
  {k : Subfield ℂ} {H K : Submodule ℂ (Sq A)} {P Q : I → Sq A}

def double (P : I → Sq A) (i : I) := P i ⊗ₖ P i
def triple (P : I → Sq A) (i : I) := double P i ⊗ₖ P i

def Separated (P : I → Sq A) := ∀ i j, P i * P j = if i = j then P i else 0

structure Marked (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (P : I → Sq A)
    (H : Submodule ℂ (Sq A)) : Prop extends Layer k Γ a (∑ i, P i) H where
  has : ∀ i, P i ∈ H
  comm : ∀ i X, X ∈ H → P i * X = X * P i

theorem Axis.separated [DecidableEq A] {S : Subalgebra ℂ (Sq A)}
    (h : Axis k Γ a S P) : Separated P := by
  intro i j
  split
  · subst j; exact (h.primitive i).idempotent
  exact h.off _ _ ‹_›

omit [Fintype I] in
theorem Separated.double (h : Separated P) : Separated (double P) := by
  intro i j
  rw [Tower.double,Tower.double,← mul_kronecker_mul,h]
  split <;> simp

omit [Fintype I] in
theorem Separated.triple (h : Separated P) : Separated (triple P) := by
  intro i j
  rw [Tower.triple,Tower.triple,← mul_kronecker_mul,h.double,h]
  split <;> simp

theorem Separated.sum_left (h : Separated P) (i : I) : (∑ j, P j)*P i = P i := by
  simp [Matrix.sum_mul,h _ i]

theorem Separated.sum_right (h : Separated P) (i : I) : P i*(∑ j, P j) = P i := by
  simp [Matrix.mul_sum,h i]

omit [Fintype A] in
theorem Shown.double (h : Shown k Γ a P) (hg : Γ.over k) : Shown k Γ (a ⊙ₕ a) (double P) := by
  obtain ⟨i,u,x⟩ := h
  exact ⟨i,u,x.tensor x (u.copies hg)⟩

omit [Fintype A] in
theorem Shown.triple (h : Shown k Γ a P) (hg : Γ.over k) :
    Shown k Γ ((a ⊙ₕ a) ⊙ₕ a) (triple P) := by
  obtain ⟨i,u,x⟩ := h
  exact ⟨i,u,(x.tensor x (u.copies hg)).tensor x (u.copies hg)⟩

omit [Fintype A] in
theorem Shown.sum (h : Shown k Γ a P) (hg : Γ.over k) : Has k Γ a (∑ i, P i) := by
  obtain ⟨i,u,x⟩ := h
  exact x.sum (u.copies hg)

theorem Shown.marked (h : Shown k Γ a P) (s : Separated P) :
    Marked k Γ a P (Submodule.span ℂ (Set.range P)) := by
  obtain ⟨i,u,x⟩ := h
  have hp (j) : P j ∈ Submodule.span ℂ (Set.range P) := Submodule.subset_span (Set.mem_range_self _)
  have he := Supported.of_span (Submodule.sum_mem _ (fun j (_ : j ∈ Finset.univ) => hp j))
    s.sum_left s.sum_right
  refine ⟨⟨he,I,inferInstance,i,P,u,x,rfl⟩,hp,?_⟩
  intro j X hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨l,rfl⟩ := hy
    by_cases hj : j = l
    · subst j; rfl
    simp [s j l,s l j,hj,Ne.symm hj]
  | zero => simp
  | add _ _ _ _ f g => rw [Matrix.mul_add,Matrix.add_mul,f,g]
  | smul z _ _ f => rw [Matrix.mul_smul,Matrix.smul_mul,f]

theorem Marked.keep (h : Marked k Γ a P H) (e : Extends k Γ Δ) : Marked k Δ a P H :=
  ⟨h.toLayer.keep e,h.has,h.comm⟩

theorem Marked.mul (h : Marked k Γ a P H) (g : Marked k Γ a P K) : Marked k Γ a P (H*K) := by
  refine ⟨h.toLayer.mul g.toLayer,fun i => (h.toSupported.le_mul g.toSupported) (h.has i),?_⟩
  intro i Z hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro X hx Y hy
    rw [← Matrix.mul_assoc,h.comm i X hx,Matrix.mul_assoc,g.comm i Y hy,Matrix.mul_assoc]
  · intro _ _ e f; rw [Matrix.mul_add,Matrix.add_mul,e,f]

theorem Transfer.marked {v : Values Γ} (t : Transfer Γ v a H K)
    (hv : inOrbitClosure Γ v) (p : ∀ i, Carries Γ v a (P i) (Q i))
    (h : Marked k Γ a P H) (g : Family k Δ a K) : Marked k Δ a Q K := by
  refine ⟨⟨t.supported hv (.total p) h.toSupported,g⟩,fun i => t.mem hv (p i) (h.has i),?_⟩
  intro i Y hy
  obtain ⟨X,hx,e⟩ := t.backward Y hy
  have hh := (p i).mul e
  rw [h.comm i X hx] at hh
  exact hh.unique (e.mul (p i)) hv

theorem op_product (h : H ≤ operators k Γ a) (g : K ≤ operators k Γ a) :
    H*K ≤ operators k Γ a := by
  intro Z hz
  exact Submodule.mul_induction_on hz (fun _ hx _ hy => op_mul (h hx) (g hy))
    (fun _ _ e f => Submodule.add_mem _ e f)

theorem local_maximum (s : Separated P) (h : Shown k Δ a P)
    (p : ∀ i, P i ∈ operators k Γ a) :
    ∃ H, (Marked k Δ a P H ∧ H ≤ operators k Γ a) ∧ Multiplicative H ∧
      ∀ K, Marked k Δ a P K ∧ K ≤ operators k Γ a → K ≤ H := by
  refine largest (k := k) (Γ := Δ) (a := a) (P := ∑ i, P i)
    ⟨_,h.marked s,Submodule.span_le.mpr ?_⟩ (fun _ u => u.1.toLayer)
    (fun _ _ u v => ⟨u.1.mul v.1,op_product u.2 v.2⟩)
  rintro _ ⟨i,rfl⟩
  exact p i

end Holant.Tower

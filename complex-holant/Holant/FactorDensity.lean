import Holant.PatternAlphabet

/-!
# Density of realizable factors over the coefficient field

Specialize the coefficients of a proposed complex separating polynomial
together with its inputs and an inverse of its nonzero value. At a
rational point the inputs can also be held constant in this specialization.
-/

open Matrix MvPolynomial
open scoped Kronecker
noncomputable section
namespace Holant
open Classical

variable {U : Type*} {I K A B : Type} {k : Subfield ℂ}

theorem Specialization.coefficients (k : Subfield ℂ) (p : MvPolynomial I ℂ) :
    ∃ t : Finset ℂ, ∀ {N : Type} {z : N → ℂ} (s : Specialization k z),
      (∀ a ∈ t, ∃ b, s.Rel a b) →
      ∃ q : MvPolynomial I ℂ, ∀ (u v : I → ℂ), (∀ i, s.Rel (u i) (v i)) →
        s.Rel (eval u p) (eval v q) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨{a},fun s h => ?_⟩
    obtain ⟨b,hb⟩ := h a (Finset.mem_singleton_self _)
    exact ⟨C b,fun u v _ => by rwa [eval_C,eval_C]⟩
  | add p q hp hq =>
    obtain ⟨t,ht⟩ := hp
    obtain ⟨r,hr⟩ := hq
    refine ⟨t ∪ r,fun s h => ?_⟩
    obtain ⟨p',hp'⟩ := ht s fun a ha => h a (Finset.mem_union_left _ ha)
    obtain ⟨q',hq'⟩ := hr s fun a ha => h a (Finset.mem_union_right _ ha)
    exact ⟨p'+q',fun u v huv => by
      rw [map_add,map_add]; exact (hp' u v huv).add (hq' u v huv)⟩
  | mul_X p i hp =>
    obtain ⟨t,ht⟩ := hp
    refine ⟨t,fun s h => ?_⟩
    obtain ⟨p',hp'⟩ := ht s h
    exact ⟨p' * X i,fun u v huv => by
      rw [map_mul,map_mul,eval_X,eval_X]; exact (hp' u v huv).mul (huv i)⟩

theorem closure_of_specializations (k : Subfield ℂ) [IsAlgClosed k] [Finite K]
    (z : K → ℂ) {c : U → I → ℂ} {x : U} {S : Set U}
    (h : ∀ {N : Type} {w : N → ℂ} (s : Specialization k w),
      (∀ i, ∃ b, s.Rel (z i) b) → ∃ y ∈ S, ∀ i, s.Rel (c x i) (c y i)) :
    x ∈ zClosure c S := by
  intro p hp
  by_contra hn
  obtain ⟨t,ht⟩ := Specialization.coefficients k p
  let w : K ⊕ (↥t ⊕ Unit) → ℂ :=
    Sum.elim z (Sum.elim Subtype.val (fun _ => (eval (c x) p)⁻¹))
  obtain ⟨s⟩ := Specialization.exists_pt k w
  obtain ⟨y,hy,hr⟩ := h s (fun i => ⟨_,s.var (.inl i)⟩)
  obtain ⟨q,hq⟩ := ht s (fun a ha => ⟨_,s.var (.inr (.inl ⟨a,ha⟩))⟩)
  have he := hq (c y) (c y) (fun i => s.constant (hr i).mem)
  rw [hp y hy] at he
  exact (hq (c x) (c y) hr).nonzero (s.var (.inr (.inr ()))) hn (he.constant_eq k.zero_mem)

namespace Replica
open Jets

def Usable (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (B : Type) :
    Set (Matrix A B ℂ) := {J | ∃ (Δ : Menu) (b : Bundle B),
      Extends k Γ Δ ∧ Alphabet k Δ b ∧ ConeMap k Δ a b J}

variable {a : Bundle A} {Γ : Menu} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {J : Matrix A B ℂ} {L : Matrix B A ℂ} {C : Sq B}

theorem encoded_dense [Nonempty B] [IsAlgClosed k] [ConjField k]
    (hq : NoQ k Γ) (hg : Γ.over k) (e : L*J = 1)
    (hp : ConeMap k Γ a a (J*L))
    (hm : ConeMap k Γ a (a ⊙ₕ a)
      (Pattern.change J L (Pattern.tensor (Multiplication.copy B ℂ))))
    (hc : ConeMap k Γ a a.dual (Pattern.cupChange J C)) (hu : IsUnit C) :
    J ∈ zClosure (fun M (p : A × B) => M p.1 p.2) (Usable k Γ a B) := by
  let z : (A × B) ⊕ (B × A) ⊕ (B × B) ⊕ Unit → ℂ :=
    Sum.elim (fun t => J t.1 t.2) (Sum.elim (fun t => L t.1 t.2)
      (Sum.elim (flat C) (fun _ => C.det⁻¹)))
  apply closure_of_specializations k z
  intro N w s h
  choose v hv using h
  let E : Matrix A B ℂ := of fun i j => v (.inl (i,j))
  let F : Matrix B A ℂ := of fun i j => v (.inr (.inl (i,j)))
  let D : Sq B := of fun i j => v (.inr (.inr (.inl (i,j))))
  have he : s.Mat J E := fun i j => hv (.inl (i,j))
  have hf : s.Mat L F := fun i j => hv (.inr (.inl (i,j)))
  have hd : s.Mat C D := fun i j => hv (.inr (.inr (.inl (i,j))))
  have ht := hf.mul he
  rw [e] at ht
  have hc' : IsUnit D := D.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr
    (hd.det.nonzero (hv (.inr (.inr (.inr ())))) (C.isUnit_iff_isUnit_det.mp hu).ne_zero))
  have hcopy : Over k (Pattern.tensor (Multiplication.copy B ℂ)) := by
    rintro i ⟨j,l⟩
    simp only [Pattern.tensor,Multiplication.copy,of_apply,diagonal_apply]
    split_ifs <;> simp
  have hmt := (he.mul (s.const_mat hcopy)).mul (hf.kron hf)
  have het : s.Mat Jᵀ Eᵀ := fun i j => he j i
  obtain ⟨Δ,b,u,ha,hj,_⟩ := encoded_alphabet hq hg (ht.preserve Over.one) he.over hf.over
    (hp.specialize hg (he.mul hf)) (hm.specialize hg hmt)
    (hc.specialize hg ((he.mul hd).mul het)) hc'
  exact ⟨E,⟨Δ,b,u,ha,hj⟩,fun p => he p.1 p.2⟩

end Replica
end Holant

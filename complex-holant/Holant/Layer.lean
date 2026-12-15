import Holant.FirstOptimum
import Holant.MeasurementImage

/-!
# Supported levels in a fixed menu

A family need only span its support idempotent. We use the ambient
space throughout, so none of the formulas depend on bases of images.
-/

open Matrix Module
open scoped Pointwise
noncomputable section
namespace Holant.Tower
open Classical Measurement Replica

variable {Γ Δ : Menu} {A B I : Type} {a : Bundle A} [Fintype A]
  {k : Subfield ℂ} {H K : Submodule ℂ (Sq A)} {P : Sq A}

def Sound (H : Submodule ℂ (Sq A)) :=
  ∀ X ∈ H, (∀ Y ∈ H, (X * Y).trace = 0) → X = 0

def Family (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (H : Submodule ℂ (Sq A)) :=
  ∃ (I : Type) (_ : Fintype I) (i : Bundle I) (F : I → Sq A),
    Alphabet k Γ i ∧ Exposed k Γ i a F ∧ Submodule.span ℂ (Set.range F) = H

structure Supported (P : Sq A) (H : Submodule ℂ (Sq A)) : Prop where
  mem : P ∈ H
  left : ∀ X ∈ H, P * X = X
  right : ∀ X ∈ H, X * P = X

structure Layer (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (P : Sq A)
    (H : Submodule ℂ (Sq A)) : Prop extends Supported P H where
  family : Family k Γ a H

def Multiplicative (H : Submodule ℂ (Sq A)) := ∀ X ∈ H, ∀ Y ∈ H, X * Y ∈ H

theorem Supported.idem (h : Supported P H) : IsIdempotentElem P := h.left P h.mem

omit [Fintype A] in
theorem Family.keep (h : Family k Γ a H) (e : Extends k Γ Δ) : Family k Δ a H := by
  obtain ⟨I,f,i,F,hi,hf,h⟩ := h
  exact ⟨I,f,i,F,hi.keep e,hf.keep e,h⟩

theorem Layer.keep (h : Layer k Γ a P H) (e : Extends k Γ Δ) : Layer k Δ a P H :=
  ⟨h.toSupported,h.family.keep e⟩

theorem Family.mul (h : Family k Γ a H) (g : Family k Γ a K) :
    Family k Γ a (H * K) := by
  obtain ⟨I,f,i,F,hi,hf,rfl⟩ := h
  obtain ⟨J,g,j,G,hj,hg,rfl⟩ := g
  refine ⟨I × J,inferInstance,i ⊙ₕ j,_,hi.pair hj,hf.product hg,?_⟩
  rw [product_range,Submodule.span_mul_span]

theorem Supported.le_mul (h : Supported P H) (g : Supported P K) : H ≤ H*K := by
  intro X hx
  rw [← h.right X hx]
  exact Submodule.mul_mem_mul hx g.mem

theorem Supported.mul_le (h : Supported P H) (g : Supported P K) : K ≤ H*K := by
  intro X hx
  rw [← g.left X hx]
  exact Submodule.mul_mem_mul h.mem hx

theorem Supported.of_span {F : I → Sq A} (h : P ∈ Submodule.span ℂ (Set.range F))
    (l : ∀ i, P*F i = F i) (r : ∀ i, F i*P = F i) :
    Supported P (Submodule.span ℂ (Set.range F)) := by
  have he (X) (hx : X ∈ Submodule.span ℂ (Set.range F)) : P*X = X ∧ X*P = X := by
    induction hx using Submodule.span_induction with
    | mem _ hi => obtain ⟨i,rfl⟩ := hi; exact ⟨l i,r i⟩
    | zero => simp
    | add _ _ _ _ e f => simp only [Matrix.mul_add,Matrix.add_mul,e.1,e.2,f.1,f.2,and_self]
    | smul z _ _ e => simp only [Matrix.mul_smul,Matrix.smul_mul,e.1,e.2,and_self]
  exact ⟨h,fun X hx => (he X hx).1,fun X hx => (he X hx).2⟩

theorem Layer.mul (h : Layer k Γ a P H) (g : Layer k Γ a P K) : Layer k Γ a P (H*K) := by
  refine ⟨?_,h.family.mul g.family⟩
  have hp := h.toSupported.le_mul g.toSupported h.mem
  obtain ⟨I,f,i,F,_,_,rfl⟩ := h.family
  obtain ⟨J,m,j,G,_,_,rfl⟩ := g.family
  rw [Submodule.span_mul_span,← product_range] at hp ⊢
  apply Supported.of_span hp
  · intro l
    rw [← Matrix.mul_assoc,h.left _ (Submodule.subset_span (Set.mem_range_self _))]
  intro l
  rw [Matrix.mul_assoc,g.right _ (Submodule.subset_span (Set.mem_range_self _))]

theorem Layer.of_gate (hp : Has k Γ a P) (he : IsIdempotentElem P) :
    Layer k Γ a P (Submodule.span ℂ (Set.range fun _ : Unit => P)) :=
  ⟨Supported.of_span (Submodule.subset_span (Set.mem_range_self ())) (fun _ => he.eq)
    (fun _ => he.eq),Unit,inferInstance,Bundle.empty,_,.empty,.constant hp,rfl⟩

theorem max_dim {R : Submodule ℂ (Sq A) → Prop} (h : ∃ H, R H) :
    ∃ H, R H ∧ ∀ K, R K → finrank ℂ K ≤ finrank ℂ H := by
  let d (H : Submodule ℂ (Sq A)) := finrank ℂ H
  have hf : (d '' {H | R H}).Finite :=
    (Set.finite_Iic (finrank ℂ (Sq A))).subset (by
      rintro _ ⟨H,_,rfl⟩; exact Submodule.finrank_le H)
  obtain ⟨H,hh⟩ := h
  obtain ⟨_,⟨T,ht,rfl⟩,he⟩ := Set.exists_max_image (d '' {H | R H}) id hf
    ⟨_,H,hh,rfl⟩
  exact ⟨T,ht,fun U hu => he _ ⟨U,hu,rfl⟩⟩

theorem largest {R : Submodule ℂ (Sq A) → Prop} (h : ∃ H, R H)
    (s : ∀ H, R H → Layer k Γ a P H) (m : ∀ H K, R H → R K → R (H*K)) :
    ∃ H, R H ∧ Multiplicative H ∧ ∀ K, R K → K ≤ H := by
  obtain ⟨H,u,hd⟩ := max_dim h
  have he (K) (v : R K) : H = H*K :=
    Submodule.eq_of_le_of_finrank_le ((s H u).toSupported.le_mul (s K v).toSupported)
      (hd _ (m H K u v))
  refine ⟨H,u,?_,fun K v => ((s H u).toSupported.mul_le (s K v).toSupported).trans (he K v).ge⟩
  intro X hx Y hy
  exact (he H u).ge (Submodule.mul_mem_mul hx hy)

end Holant.Tower

import Holant.Spanning

/-!
# Available projection for the bilinear trace form

The coefficient matrix of the projection is obtained by sandwiching
an inner inverse of the *bilinear* Gram matrix. Only this classical
Gram matrix needs an adjoint.
-/
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical Measurement

variable {A I : Type} [Fintype A] [Fintype I]

def synthesis (F : I → Sq A) : Matrix (A × A) I ℂ := Matrix.of fun z i => F i z.1 z.2
def analysisMap (F : I → Sq A) : Matrix I (A × A) ℂ := Matrix.of fun i z => F i z.2 z.1

omit [Fintype A] in
theorem synthesis_apply (F : I → Sq A) (v : I → ℂ) :
    synthesis F *ᵥ v = flat (blend F v) := by
  ext j
  simp only [synthesis,of_apply,mulVec,dotProduct,flat,blend,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype I] in
theorem analysis_apply (F : I → Sq A) (X : Sq A) (i : I) :
    (analysisMap F *ᵥ flat X) i = (F i * X).trace := by
  simp only [analysisMap,flat,mulVec,dotProduct,of_apply,Fintype.sum_prod_type,trace,
    diag_apply,mul_apply]
  rw [Finset.sum_comm]

omit [Fintype I] in
theorem gram_entry (F : I → Sq A) (i j : I) :
    (analysisMap F * synthesis F) i j = (F i * F j).trace := analysis_apply F _ _

variable {F : I → Sq A} {a : Bundle A} {i : Bundle I} {k : Subfield ℂ} {Γ : Menu}

omit [Fintype A] in
theorem Measurement.Exposed.synthesis (h : Exposed k Γ i a F) (hi : Alphabet k Γ i) :
    Admits k Γ (ends a) i (Holant.synthesis F) :=
  table_admits hi (.perm (.comm _ _) h)

omit [Fintype A] [Fintype I] in
theorem Measurement.Exposed.analysis (h : Exposed k Γ i a F) :
    HasMap k Γ i (ends a) (analysisMap F) := by
  unfold HasMap ends
  rw [Bundle.dual_pair,Bundle.dual_dual]
  exact .perm (.prod (.refl _) (.comm _ _)) h

variable [DecidableEq A] {S : Subalgebra ℂ (Sq A)}

structure TraceProjection (S : Subalgebra ℂ (Sq A)) (P : Sq (A × A)) : Prop where
  range : ∀ X, act P X ∈ S
  fixes : ∀ X ∈ S, act P X = X
  kills : ∀ X, (∀ Y ∈ S, (Y * X).trace = 0) → act P X = 0

namespace TraceProjection

variable {P Q : Sq (A × A)}

theorem idem (h : TraceProjection S P) : P * P = P :=
  super_ext fun _ => by rw [act_mul,h.fixes _ (h.range _)]

theorem of_gram (s : Spans F S) (e : TraceFaithful S)
    {J : Sq I} (h : InnerInverse (analysisMap F * synthesis F) J) :
    TraceProjection S (synthesis F * J * analysisMap F) := by
  let R := synthesis F * J * analysisMap F
  have he (X : Sq A) : act R X = blend F (J *ᵥ analysisMap F *ᵥ flat X) := by
    apply flat_injective
    rw [flat_act,show R = synthesis F * J * analysisMap F from rfl,← mulVec_mulVec,← mulVec_mulVec,synthesis_apply]
  have hr (X) : act R X ∈ S := by rw [he]; exact s.mix _
  refine ⟨hr,?_,?_⟩
  · intro X hX
    change act R X = X
    obtain ⟨v,hv⟩ := s.rep hX
    have hh : analysisMap F *ᵥ flat (act R X) = analysisMap F *ᵥ flat X := by
      rw [← hv,flat_act,← synthesis_apply,show R = synthesis F * J * analysisMap F from rfl,← mulVec_mulVec,← mulVec_mulVec,
        mulVec_mulVec _ (analysisMap F) (synthesis F),mulVec_mulVec v,h.range]
    apply sub_eq_zero.mp
    apply e _ (S.sub_mem (hr _) hX)
    intro Y hy
    obtain ⟨u,rfl⟩ := s.rep hy
    rw [trace_mul_comm]
    simp only [blend,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Matrix.mul_sub,trace_sub,← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← analysis_apply,← analysis_apply,hh,sub_self]
  · intro X hX
    change act R X = 0
    have hz : analysisMap F *ᵥ flat X = 0 :=
      funext fun j => (analysis_apply F X j).trans (hX _ (s.mem j))
    rw [he,hz,mulVec_zero]
    simp [blend]

end TraceProjection

theorem Measurement.Exposed.trace_projection [IsAlgClosed k] [ConjField k]
    (h : Exposed k Γ i a F) (hg : Γ.over k) (hi : Alphabet k Γ i) (hq : NoQ k Γ)
    (s : Spans F S) (e : Separates S {T | Has k Γ a T}) :
    TraceFaithful S ∧ ∃ P, TraceProjection S P ∧ Admits k Γ (ends a) (ends a) P := by
  have hf := h.faithful hg hi hq s e
  have u := h.synthesis hi
  have v := h.analysis.admits
  obtain ⟨J,g,hw⟩ := (v.mul u).inner_inverse hg hi hi
  exact ⟨hf,_,.of_gram s hf g,(u.mul hw).mul v⟩

end Holant

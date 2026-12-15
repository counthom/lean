import Holant.ThreeLevels

/-!
# An exposed multiplicative space with nondegenerate trace has an available unit

The unit represents the trace functional under the trace pairing.
This works for a subalgebra with no specified identity. The physical
construction uses an inner inverse of the labelled Gram matrix and
closes the two inputs of the resulting operator.
-/

open Matrix Module
noncomputable section
namespace Holant.Tower
open Classical Measurement

variable {Γ : Menu} {A I : Type} {a : Bundle A} [Fintype A] [Fintype I]
  {k : Subfield ℂ} {H : Submodule ℂ (Sq A)} {P : Sq A}

theorem Sound.represents (h : Sound H) :
    ∃ P ∈ H, ∀ X ∈ H, (P*X).trace = X.trace := by
  have he : (form H).range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [sound_rank h,Subspace.dual_finrank_eq]
  obtain ⟨p,hp⟩ := LinearMap.range_eq_top.mp he ((traceLinearMap A ℂ ℂ).comp H.subtype)
  exact ⟨p.val,p.property,fun X hx => DFunLike.congr_fun hp (⟨X,hx⟩ : H)⟩

theorem Sound.unit (h : Sound H) (m : Multiplicative H) : ∃ P, Supported P H := by
  obtain ⟨P,hp,t⟩ := h.represents
  refine ⟨P,hp,?_,?_⟩
  · intro X hx
    apply sub_eq_zero.mp
    apply h _ (H.sub_mem (m _ hp _ hx) hx)
    intro Y hy
    rw [Matrix.sub_mul,trace_sub,Matrix.mul_assoc,t _ (m _ hx _ hy),sub_self]
  intro X hx
  apply sub_eq_zero.mp
  apply h _ (H.sub_mem (m _ hx _ hp) hx)
  intro Y hy
  rw [Matrix.sub_mul,trace_sub,Matrix.mul_assoc,trace_mul_comm X,Matrix.mul_assoc,
    t _ (m _ hy _ hx),trace_mul_comm,sub_self]

theorem gram_detect (F : I → Sq A)
    (h : Sound (Submodule.span ℂ (Set.range F)))
    {X Y} (hx : X ∈ Submodule.span ℂ (Set.range F))
    (hy : Y ∈ Submodule.span ℂ (Set.range F))
    (e : analysisMap F *ᵥ flat X = analysisMap F *ᵥ flat Y) : X = Y := by
  apply sub_eq_zero.mp
  apply h _ (Submodule.sub_mem _ hx hy)
  intro Z hz
  obtain ⟨u,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz
  rw [trace_mul_comm]
  simp only [Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Matrix.mul_sub,trace_sub]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro j _
  rw [← analysis_apply,← analysis_apply,e]

theorem gram_unit [DecidableEq A] (F : I → Sq A)
    (h : Sound (Submodule.span ℂ (Set.range F)))
    (p : Supported P (Submodule.span ℂ (Set.range F))) {J : Sq I}
    (j : InnerInverse (analysisMap F * synthesis F) J) :
    act (synthesis F * J * analysisMap F) 1 = P := by
  have he : analysisMap F *ᵥ flat 1 = analysisMap F *ᵥ flat P := by
    ext i
    rw [analysis_apply,analysis_apply,Matrix.mul_one,
      p.right _ (Submodule.subset_span (Set.mem_range_self i))]
  have h1 : flat (act (synthesis F * J * analysisMap F) 1) =
      synthesis F *ᵥ J *ᵥ analysisMap F *ᵥ flat P := by
    rw [flat_act,← mulVec_mulVec,← mulVec_mulVec,he]
  refine gram_detect F h ?_ p.mem ?_
  · rw [synthesis_apply] at h1
    rw [flat_injective h1]
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨_,rfl⟩
  rw [h1]
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp p.mem
  change blend F v = P at hv
  rw [← hv,← synthesis_apply,mulVec_mulVec _ (analysisMap F) (synthesis F),mulVec_mulVec v,
    j.range]

theorem Family.unit [DecidableEq A] [IsAlgClosed k] [ConjField k]
    (h : Family k Γ a H) (hg : Γ.over k) (s : Sound H) (m : Multiplicative H) :
    ∃ P, Supported P H ∧ Admits k Γ a a P := by
  obtain ⟨I,_,i,F,hi,hf,rfl⟩ := h
  obtain ⟨P,p⟩ := s.unit m
  have u := hf.synthesis hi
  have v := hf.analysis.admits
  obtain ⟨J,g,hw⟩ := (v.mul u).inner_inverse hg hi hi
  refine ⟨P,p,?_⟩
  rw [← gram_unit F s p g]
  intro Δ e
  obtain ⟨Λ,f,w⟩ := (u.mul hw |>.mul v) e
  exact ⟨Λ,f,HasMap.act_one w⟩

end Holant.Tower

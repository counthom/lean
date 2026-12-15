import Holant.TraceProjection

/-!
# Normalized families

Identity is required only in the span. All coefficients are used in
linear algebra, without introducing any new tensor entries. The fixed
length is positive, so we never need a choice between different words
at a physical slot.
-/
open Matrix Module
open scoped Pointwise MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical Measurement

variable {A I J : Type} [Fintype A] [DecidableEq A] {F : I → Sq A} {G : J → Sq A}
  {a : Bundle A} {i : Bundle I} {j : Bundle J} {k : Subfield ℂ} {Γ : Menu}

def Normalized (F : I → Sq A) : Prop := 1 ∈ Submodule.span ℂ (Set.range F)

omit [Fintype A] [DecidableEq A] in
theorem product_range (F : I → Sq A) (G : J → Sq A) [Fintype A] :
    Set.range (fun z : I × J => F z.1 * G z.2) = Set.range F * Set.range G := by
  ext X
  constructor
  · rintro ⟨⟨r,s⟩,rfl⟩
    exact Set.mul_mem_mul ⟨r,rfl⟩ ⟨s,rfl⟩
  · rintro ⟨_,⟨r,rfl⟩,_,⟨s,rfl⟩,rfl⟩
    exact ⟨(r,s),rfl⟩

theorem Normalized.joint (h : Normalized F) (e : Normalized G) :
    Normalized (fun z : I × J => F z.1 * G z.2) ∧
    Algebra.adjoin ℂ (Set.range (fun z : I × J => F z.1 * G z.2)) =
      Algebra.adjoin ℂ (Set.range F ∪ Set.range G) := by
  rw [Normalized,product_range,← Submodule.span_mul_span]
  refine ⟨by simpa using Submodule.mul_mem_mul h e, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hx)) (Algebra.subset_adjoin (Or.inr hy))
  · have hh : Submodule.span ℂ (Set.range F) * Submodule.span ℂ (Set.range G) ≤
        (Algebra.adjoin ℂ (Set.range F * Set.range G)).toSubmodule := by
      rw [Submodule.span_mul_span,Submodule.span_le]
      exact Algebra.subset_adjoin
    apply Algebra.adjoin_le
    rintro z (hz|hz)
    · apply hh
      simpa using Submodule.mul_mem_mul
        (Submodule.subset_span (R := ℂ) hz) e
    · apply hh
      simpa using Submodule.mul_mem_mul h (Submodule.subset_span (R := ℂ) hz)

theorem power_spans {S : Set (Sq A)} (h : (1 : Sq A) ∈ Submodule.span ℂ S) :
    ∃ n : ℕ, Submodule.span ℂ (S ^ (n + 1)) = (Algebra.adjoin ℂ S).toSubmodule := by
  let V := Submodule.span ℂ S
  let r (n : ℕ) := finrank ℂ ↥(V ^ n)
  have hr : (Set.range r).Finite := (Set.finite_Iic (finrank ℂ (Sq A))).subset (by
    rintro _ ⟨n,rfl⟩
    exact Submodule.finrank_le _)
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := Set.exists_max_image (Set.range r) id hr (Set.range_nonempty _)
  have hv : 1 ≤ V := Submodule.one_le.mpr h
  have he (m : ℕ) (hm : n ≤ m) : V ^ n = V ^ m :=
    Submodule.eq_of_le_of_finrank_le (pow_le_pow_right' hv hm) (hn _ ⟨m,rfl⟩)
  have hs : V ≤ V ^ n := by
    rw [he (n+1) (by omega)]
    simpa using (pow_le_pow_right' hv (by omega : 1 ≤ n+1))
  have hm : V ^ n * V ^ n ≤ V ^ n := by
    rw [← pow_add,← he (n+n) (by omega)]
  refine ⟨n,?_⟩
  rw [← Submodule.span_pow]
  change V ^ (n+1) = _
  rw [← he (n+1) (by omega)]
  apply le_antisymm
  · have hu : V ≤ (Algebra.adjoin ℂ S).toSubmodule := Submodule.span_le.mpr Algebra.subset_adjoin
    suffices ∀ m : ℕ, V ^ m ≤ (Algebra.adjoin ℂ S).toSubmodule from this _
    intro m
    induction m with
    | zero => rw [pow_zero]; exact Submodule.one_le.mpr (Subalgebra.one_mem _)
    | succ m ih =>
      rw [pow_succ]
      exact Submodule.mul_le.mpr fun _ h₁ _ h₂ => Subalgebra.mul_mem _ (ih h₁) (hu h₂)
  · intro X hX
    change X ∈ Algebra.adjoin ℂ S at hX
    induction hX using Algebra.adjoin_induction with
    | mem _ hx => exact hs (Submodule.subset_span hx)
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (hs h)
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul _ _ _ _ hx hy => exact hm (Submodule.mul_mem_mul hx hy)

namespace Measurement.Exposed

theorem words_pos [Fintype I] (h : Exposed k Γ i a F) (hi : Alphabet k Γ i) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (j : Bundle J) (G : J → Sq A),
      Alphabet k Γ j ∧ Exposed k Γ j a G ∧ Set.range G = Set.range F ^ (n+1) := by
  induction n with
  | zero => exact ⟨I,inferInstance,i,F,hi,h,(pow_one _).symm⟩
  | succ n ih =>
    obtain ⟨J,f,j,G,hj,g,he⟩ := ih
    refine ⟨J × I,inferInstance,j ⊙ₕ i,_,hj.pair hi,g.product h,?_⟩
    rw [product_range,he,pow_succ _ (n+1)]

theorem spanning [Fintype I] (h : Exposed k Γ i a F) (hi : Alphabet k Γ i) (hn : Normalized F) :
    ∃ (J : Type) (_ : Fintype J) (j : Bundle J) (G : J → Sq A),
      Alphabet k Γ j ∧ Exposed k Γ j a G ∧ Spans G (Algebra.adjoin ℂ (Set.range F)) := by
  obtain ⟨n,he⟩ := power_spans hn
  obtain ⟨J,f,j,G,hj,g,hu⟩ := h.words_pos hi n
  exact ⟨J,f,j,G,hj,g,by rwa [Spans,hu]⟩

/-- The nondegeneracy and projection conclusions of the exposed algebra
theorem, with no supplied product span, inner inverse or triangle. -/
theorem algebra [Fintype I] [IsAlgClosed k] [ConjField k] (h : Exposed k Γ i a F)
    (hg : Γ.over k) (hi : Alphabet k Γ i) (hq : NoQ k Γ) (hn : Normalized F)
    (e : Separates (Algebra.adjoin ℂ (Set.range F)) {T | Has k Γ a T}) :
    let S := Algebra.adjoin ℂ (Set.range F)
    TraceFaithful S ∧ ∃ P, TraceProjection S P ∧ Admits k Γ (ends a) (ends a) P := by
  obtain ⟨_,_,_,_,hj,g,s⟩ := h.spanning hi hn
  exact g.trace_projection hg hj hq s e

end Measurement.Exposed
end Holant

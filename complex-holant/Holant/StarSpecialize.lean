import Holant.ApproxComplex
import Holant.Specialize

/-!
# Specialization respecting conjugation

The polynomial identities of one tuple form a finitely generated ideal.
Apply the approximation to a tuple containing its own conjugate, then
choose a single index where all ideal generators vanish.
-/

open Filter MvPolynomial
noncomputable section
namespace Holant
open Classical

variable {k : Subfield ℂ} {E : Subfield ℝ} {J : Type} {z : J → ℂ}

namespace RealDescent

theorem Both.add {z w : ℂ} (hz : Both E z) (hw : Both E w) : Both E (z+w) :=
  ⟨E.add_mem hz.1 hw.1,E.add_mem hz.2 hw.2⟩

theorem Both.mul {z w : ℂ} (hz : Both E z) (hw : Both E w) : Both E (z*w) :=
  ⟨E.sub_mem (E.mul_mem hz.1 hw.1) (E.mul_mem hz.2 hw.2),
    E.add_mem (E.mul_mem hz.1 hw.2) (E.mul_mem hz.2 hw.1)⟩

variable [IsAlgClosed k] [ConjField k]

theorem Approx.polynomial (a : Approx (realPart k) E) (hz : ∀ i, Both E (z i))
    (p : MvPolynomial J k) :
    Both E (aeval z p) ∧ ∀ᶠ n in atTop, aeval (a.atC n ∘ z) p = a.atC n (aeval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    obtain ⟨hr,hi⟩ := both_of_mem c.property
    exact ⟨⟨a.le hr,a.le hi⟩,(a.complex_fix c.property).mono fun _ h => h.symm⟩
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨hp.1.add hq.1,?_⟩
    filter_upwards [hp.2,hq.2,a.complex_add hp.1 hq.1] with n h g e
    rw [h,g,e]
  | mul_X p i hp =>
    simp only [map_mul,aeval_X]
    refine ⟨hp.1.mul (hz i),?_⟩
    filter_upwards [hp.2,a.complex_mul hp.1 (hz i)] with n h e
    rw [h,e]
    rfl

theorem Approx.relations [Finite J] (a : Approx (realPart k) E) (hz : ∀ i, Both E (z i)) :
    ∀ᶠ n in atTop, ∀ p : MvPolynomial J k, aeval z p = 0 →
      aeval (a.atC n ∘ z) p = 0 := by
  let I := RingHom.ker (aeval z : MvPolynomial J k →ₐ[k] ℂ)
  obtain ⟨s,hs,he⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian I)
  have ht : ∀ᶠ n in atTop, ∀ p ∈ s, aeval (a.atC n ∘ z) p = 0 := by
    refine (eventually_all_finite hs).mpr fun p hp => ?_
    have h₀ : aeval z p = 0 := RingHom.mem_ker.mp (show p ∈ I by
      rw [← he]; exact Submodule.subset_span hp)
    filter_upwards [(a.polynomial hz p).2,a.complex_fix k.zero_mem] with n h g
    rw [h,h₀,g]
  filter_upwards [ht] with n hn
  have h : I ≤ RingHom.ker (aeval (a.atC n ∘ z) : MvPolynomial J k →ₐ[k] ℂ) := by
    rw [← he]
    exact Submodule.span_le.mpr fun p hp => RingHom.mem_ker.mpr (hn p hp)
  exact fun _ hp => RingHom.mem_ker.mp (h (RingHom.mem_ker.mpr hp))

theorem Approx.choose_point [Finite J] (a : Approx (realPart k) E)
    (hz : ∀ i, Both E (z i)) :
    ∀ᶠ n in atTop, ∃ s : Specialization k z, ∀ i, s.Rel (z i) (a.atC n (z i)) := by
  filter_upwards [a.relations hz] with n hn
  let pt (i : J) : k := ⟨a.atC n (z i),a.complex_mem n _⟩
  have he (p : MvPolynomial J k) (hp : aeval z p = 0) : aeval pt p = 0 := by
    apply (algebraMap k ℂ).injective
    rw [← aeval_algebraMap_apply,map_zero]
    exact hn _ hp
  let s : Specialization k z := ⟨pt,he⟩
  exact ⟨s,fun i => s.var i⟩

theorem simultaneous (k : Subfield ℂ) [IsAlgClosed k] [ConjField k] [Fintype J] (z : J → ℂ) :
    ∃ s : Specialization k (Sum.elim z (fun i => star (z i))),
      ∀ i, ∃ y, s.Rel (z i) y ∧ s.Rel (star (z i)) (star y) := by
  let S := Finset.univ.image (fun i => (z i).re) ∪ Finset.univ.image (fun i => (z i).im)
  obtain ⟨E,hE,⟨a⟩⟩ := approximations (real_closed k) S
  have hz (i : J) : Both E (z i) :=
    ⟨hE _ (Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
      hE _ (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))))⟩
  let u := Sum.elim z (fun i => star (z i))
  have hu : ∀ i, Both E (u i)
    | .inl i => hz i
    | .inr i => ⟨(hz i).1,E.neg_mem (hz i).2⟩
  have hc : ∀ᶠ n in atTop, ∀ i, a.atC n (star (z i)) = star (a.atC n (z i)) :=
    eventually_all.mpr fun i => a.complex_star (hz i)
  obtain ⟨n,⟨s,hs⟩,hn⟩ := ((a.choose_point hu).and hc).exists
  exact ⟨s,fun i => ⟨a.atC n (z i),hs (.inl i),by rw [← hn i]; exact hs (.inr i)⟩⟩

end RealDescent

theorem star_specialize {U : Type*} [Finite U] (k : Subfield ℂ) [IsAlgClosed k] [ConjField k]
    (x : U → ℂ) : ∃ (I : Type) (z : I → ℂ) (s : Specialization k z),
      ∀ i, ∃ y, s.Rel (x i) y ∧ s.Rel (star (x i)) (star y) := by
  let := Fintype.ofFinite U
  let e := Fintype.equivFin U
  obtain ⟨s,hs⟩ := RealDescent.simultaneous k (x ∘ e.symm)
  exact ⟨_,_,s,fun i => by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hs (e i)⟩

end Holant

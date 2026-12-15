import Holant.Specialize
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Descent of polynomial closures

For a set with dense rational points, a specialization of a point in
its closure belongs to the same closure. Polynomials over the full
complex field are handled by applying a separating linear functional
to their coefficients.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant
open Classical

variable {k : Subfield ℂ} {I J : Type} {z : J → ℂ}
  {T : Type*} {coord : T → I → ℂ} {O : Set T}
  {x y : T} {s : Specialization k z}

def RationallyDense (k : Subfield ℂ) (coord : T → I → ℂ) (O : Set T) : Prop :=
  ∀ p : MvPolynomial I k, (∀ x ∈ O, (∀ i, coord x i ∈ k) → aeval (coord x) p = 0) →
    ∀ x ∈ O, aeval (coord x) p = 0

theorem Specialization.Rel.constant_eq {a b : ℂ} (h : s.Rel a b) (ha : a ∈ k) :
    b = a := h.unique (s.constant ha)

theorem Specialization.Rel.nonzero {a b c : ℂ} (h : s.Rel a b)
    (hi : s.Rel a⁻¹ c) (ha : a ≠ 0) : b ≠ 0 := by
  have he := (h.mul hi).constant_eq (by rw [mul_inv_cancel₀ ha]; exact k.one_mem)
  rw [mul_inv_cancel₀ ha] at he
  exact left_ne_zero_of_mul_eq_one he

theorem Specialization.polynomial {u v : I → ℂ} (h : ∀ i, s.Rel (u i) (v i))
    (p : MvPolynomial I k) : s.Rel (aeval u p) (aeval v p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C]
    exact s.constant a.property
  | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul,map_mul,aeval_X,aeval_X]; exact hp.mul (h i)

theorem lower_coefficients (L : ℂ →ₗ[k] k) (p : MvPolynomial I ℂ) :
    ∃ r : MvPolynomial I k, ∀ u : I → ℂ, (∀ i, u i ∈ k) →
      aeval u r = (L (eval u p) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C (L a),fun u _ => ?_⟩
    rw [aeval_C,eval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨t,ht⟩ := hq
    exact ⟨r+t,fun u hu => by rw [map_add,hr u hu,ht u hu,map_add,map_add,Subfield.coe_add]⟩
  | mul_X p i hp =>
    obtain ⟨r,hr⟩ := hp
    refine ⟨r * X i,fun u hu => ?_⟩
    rw [map_mul,aeval_X,hr u hu,map_mul,eval_X]
    have he (v : ℂ) : L (v * u i) = L v * (⟨u i,hu i⟩ : k) := by
      rw [mul_comm,mul_comm (L v)]
      exact L.map_smul (⟨u i,hu i⟩ : k) v
    rw [he,Subfield.coe_mul]

theorem RationallyDense.specialize (h : RationallyDense k coord O)
    (hx : x ∈ zClosure coord O) (hr : ∀ i, s.Rel (coord x i) (coord y i)) :
    y ∈ zClosure coord O := by
  intro p hp
  by_contra hn
  have ht : eval (coord y) p ∉ (⊥ : Submodule k ℂ) := hn
  obtain ⟨L,hl,_⟩ := Submodule.exists_le_ker_of_notMem ht
  obtain ⟨r,he⟩ := lower_coefficients L p
  have h₀ : ∀ w ∈ O, aeval (coord w) r = 0 := by
    apply h
    intro w hw hu
    rw [he _ hu,hp w hw,map_zero,Subfield.coe_zero]
  have h₁ : aeval (coord x) r = 0 := by
    have hh := hx (MvPolynomial.map (algebraMap k ℂ) r)
    simp only [eval_map,← aeval_def] at hh
    exact hh h₀
  have h₂ := Specialization.polynomial hr r
  rw [h₁,he _ (fun i => (hr i).mem)] at h₂
  exact hl (Subtype.ext (h₂.constant_eq k.zero_mem))

end Holant

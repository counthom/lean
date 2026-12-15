import Holant.Mode
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial closure of positive powers

The proof allows repeated bases, a zero eigenspace and complex coefficients.
An elementary shift argument replaces an explicit Vandermonde inverse. It
works for every multiplicative, zero-preserving reweighting, including
conjugation, generalized reciprocals, and real powers of absolute values.
-/

open Matrix MvPolynomial
open scoped ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {I J : Type}

/-- Finite interpolation. Remove one base at a time by subtracting a
multiple of the previous equation. Coincident bases need no case split
in the statement. -/
theorem interpolate (s : Finset I) (z a : I → ℂ) (f : ℂ → ℂ)
    (h : ∀ n : ℕ, ∑ i ∈ s, a i * z i ^ n = 0) : ∑ i ∈ s, a i * f (z i) = 0 := by
  induction s using Finset.induction_on generalizing a f with
  | empty => simp
  | @insert i s hi ih =>
    have h₀ : a i + ∑ j ∈ s, a j = 0 := by simpa [hi] using h 0
    have hh (n : ℕ) : ∑ j ∈ s, (a j * (z j - z i)) * z j ^ n = 0 := by
      calc
        _ = (∑ j ∈ insert i s, a j * z j ^ (n + 1)) -
            (∑ j ∈ insert i s, a j * z j ^ n) * z i := by
              rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, add_sub_add_comm,
                show a i * z i ^ (n + 1) - a i * z i ^ n * z i = 0 by ring, zero_add,
                Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [h, h, zero_mul, sub_zero]
    have hm := ih (fun j => a j * (z j - z i))
      (fun x => (f x - f (z i)) / (x - z i)) hh
    have he (j) :
        a j * (z j - z i) * ((f (z j) - f (z i)) / (z j - z i)) =
          a j * f (z j) - a j * f (z i) := by
      by_cases hj : z j = z i
      · simp [hj]
      rw [mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.mpr hj), mul_sub]
    simp only [he, Finset.sum_sub_distrib, ← Finset.sum_mul] at hm
    rw [Finset.sum_insert hi, sub_eq_zero.mp hm, ← add_mul, h₀, zero_mul]

theorem interpolate_pos (s : Finset I) (z a : I → ℂ) (f : ℂ → ℂ)
    (hf : f 0 = 0) (h : ∀ n : ℕ, ∑ i ∈ s, a i * z i ^ (n+1) = 0) :
    ∑ i ∈ s, a i * f (z i) = 0 := by
  have hh (n : ℕ) : ∑ i ∈ s, a i * z i * z i ^ n = 0 := by
    simpa only [pow_succ', mul_assoc] using h n
  refine Eq.trans ?_ (interpolate s z _ (fun x => f x / x) hh)
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : z i = 0
  · simp [hi, hf]
  rw [mul_assoc, mul_div_cancel₀ _ hi]

/-- Polynomial closure in specified coordinates. -/
def zClosure {T : Type*} (coord : T → I → ℂ) (S : Set T) : Set T :=
  {t | ∀ p : MvPolynomial I ℂ, (∀ s ∈ S, eval (coord s) p = 0) → eval (coord t) p = 0}

theorem mem_zClosure {T : Type*} {coord : T → I → ℂ} {S : Set T} {x : T} (h : x ∈ S) :
    x ∈ zClosure coord S := fun _ h' => h' _ h

theorem zClosure_mono {T : Type*} {coord : T → I → ℂ} {S S' : Set T} (h : S ⊆ S') :
    zClosure coord S ⊆ zClosure coord S' :=
  fun _ hx p hp => hx p fun s hs => hp s (h hs)

/-- A finite exponential sum and its value after a multiplicative
substitution on the bases. The sequence starts at exponent one. -/
def Reweight (φ : ℂ →*₀ ℂ) (u : ℕ → ℂ) (b : ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a z : J → ℂ),
    (∀ n, u n = ∑ j, a j * z j ^ (n+1)) ∧ b = ∑ j, a j * φ (z j)

namespace Reweight

variable (φ : ℂ →*₀ ℂ) {u v : ℕ → ℂ} {b c : ℂ}

theorem const (a : ℂ) : Reweight φ (fun _ => a) a :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => 1, by simp⟩

variable {φ}

theorem add (h : Reweight φ u b) (k : Reweight φ v c) :
    Reweight φ (fun n => u n + v n) (b + c) := by
  obtain ⟨J,_,a,x,hx,rfl⟩ := h
  obtain ⟨K,_,d,y,hy,rfl⟩ := k
  refine ⟨J ⊕ K, inferInstance, Sum.elim a d, Sum.elim x y, ?_, ?_⟩ <;>
    simp [Fintype.sum_sum_type, hx, hy]

theorem mul (h : Reweight φ u b) (k : Reweight φ v c) :
    Reweight φ (fun n => u n * v n) (b * c) := by
  obtain ⟨J,_,a,x,hx,rfl⟩ := h
  obtain ⟨K,_,d,y,hy,rfl⟩ := k
  refine ⟨J × K, inferInstance, fun i => a i.1 * d i.2, fun i => x i.1 * y i.2, ?_, ?_⟩
  · intro n
    dsimp only
    rw [hx, hy, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring

theorem vanishes (h : Reweight φ u b) (hu : ∀ n, u n = 0) : b = 0 := by
  obtain ⟨J,_,a,x,hx,rfl⟩ := h
  exact interpolate_pos _ _ _ φ (map_zero φ) (fun n => (hx n).symm.trans (hu n))

theorem polynomial {r : ℕ → I → ℂ} {t : I → ℂ} (h : ∀ i, Reweight φ (fun n => r n i) (t i))
    (p : MvPolynomial I ℂ) : Reweight φ (fun n => eval (r n) p) (eval t p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (show Reweight φ (fun _ => eval t (C a)) (eval t (C a)) from const φ _)
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (h i)

theorem closure {T : Type*} {coord : T → I → ℂ} {r : ℕ → T} {t : T}
    (h : ∀ i, Reweight φ (fun n => coord (r n) i) (coord t i)) :
    t ∈ zClosure coord (Set.range r) := by
  intro p hp
  exact (polynomial (r := fun n => coord (r n)) h p).vanishes
    (fun n => hp _ ⟨n,rfl⟩)

end Reweight
end Holant

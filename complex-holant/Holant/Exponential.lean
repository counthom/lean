import Holant.Newton
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# An integral domain of exponential polynomial sequences

With finitely generated torsion-free bases the monoid algebra over the
polynomial ring has no zero divisors. Distinct bases are separated by
the generalized eigenspaces of translation.
-/

open Module Polynomial
noncomputable section
namespace Holant.Words
open Classical

variable {H : Submonoid ℂˣ} {f g : ℕ → ℂ} {A : Type}

theorem poly_nat {p : ℂ[X]} (h : ∀ n : ℕ, eval (n : ℂ) p = 0) : p = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
  rintro _ ⟨n,rfl⟩
  exact (h n).trans eval_zero.symm

theorem exp_ne {z : ℂ} (hz : z ≠ 0) {p : ℂ[X]} (hp : p ≠ 0) :
    expTerm z p ≠ 0 := by
  intro he
  apply hp
  exact poly_nat fun n =>
    (mul_eq_zero.mp (show eval (n : ℂ) p * z^n = 0 from congrFun he n)).resolve_right
      (pow_ne_zero _ hz)

abbrev ExpAlg (H : Submonoid ℂˣ) := MonoidAlgebra ℂ[X] H

def base (z : H) : ℂ := z.val.val
theorem base_inj : Function.Injective (base (H := H)) :=
  fun _ _ he => Subtype.ext (Units.ext he)

def exponential (H : Submonoid ℂˣ) (n : ℕ) : H →* ℂ where
  toFun z := base z ^ n
  map_mul' x y := mul_pow (base x) (base y) n
  map_one' := one_pow _

def atNat (n : ℕ) : ExpAlg H →+* ℂ :=
  MonoidAlgebra.liftNCRingHom (evalRingHom n) (exponential H n) (fun _ _ => Commute.all _ _)

theorem atNat_single (z : H) (p : ℂ[X]) (n : ℕ) :
    atNat n (MonoidAlgebra.single z p) = expTerm (base z) p n := by
  rw [atNat,MonoidAlgebra.liftNCRingHom_single]
  rfl

theorem detected (x : ExpAlg H) (h : ∀ n, atNat n x = 0) : x = 0 := by
  let S := x.coeff.support
  let v (i : ↥S) := expTerm (base i.val) (x.coeff i.val)
  have he : LinearIndependent ℂ v := by
    refine iSupIndep.linearIndependent _ (shift.independent_maxGenEigenspace.comp
      (base_inj.comp (Subtype.val_injective : Function.Injective (fun i : ↥S => i.val))))
      (fun i => exp_mem _ _) (fun i => ?_)
    exact exp_ne (Units.ne_zero i.val.val) (Finsupp.mem_support_iff.mp i.property)
  have hs : ∑ i : ↥S, (1 : ℂ) • v i = 0 := by
    simp only [one_smul]
    funext n
    rw [Finset.sum_apply]
    have hn := h n
    rw [← x.sum_coeff_single] at hn
    rw [Finsupp.sum,map_sum] at hn
    simp only [atNat_single] at hn
    exact (Finset.sum_attach S (fun z => expTerm (base z) (x.coeff z) n)).trans hn
  have hh : S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun i hi => one_ne_zero ((Fintype.linearIndependent_iff.mp he _ hs) ⟨i,hi⟩)
  rw [← x.sum_coeff_single,Finsupp.sum]
  rw [show x.coeff.support = ∅ from hh,Finset.sum_empty]

def Exp (H : Submonoid ℂˣ) (f : ℕ → ℂ) := ∃ x : ExpAlg H, ∀ n, atNat n x = f n

theorem Exp.single (z : H) (p : ℂ[X]) : Exp H (expTerm (base z) p) :=
  ⟨_,atNat_single z p⟩

theorem Exp.const (H : Submonoid ℂˣ) (c : ℂ) : Exp H (fun _ => c) := by
  have he : expTerm (base (1 : H)) (C c) = fun _ => c := by
    funext n
    change eval (n : ℂ) (C c) * 1^n = _
    simp
  exact he ▸ Exp.single (1 : H) (C c)

theorem Exp.add (hf : Exp H f) (hg : Exp H g) : Exp H (fun n => f n + g n) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  exact ⟨x+y,fun n => by rw [map_add,hx,hy]⟩

theorem Exp.mul (hf : Exp H f) (hg : Exp H g) : Exp H (fun n => f n * g n) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  exact ⟨x*y,fun n => by rw [map_mul,hx,hy]⟩

theorem Exp.prime [Monoid.FG H] [IsMulTorsionFree H] (hf : Exp H f) (hg : Exp H g)
    (h : ∀ n, f n * g n = 0) : (∀ n, f n = 0) ∨ ∀ n, g n = 0 := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  have he := detected (x*y) (fun n => by rw [map_mul,hx,hy,h])
  let : CancelCommMonoid H := { (inferInstance : CommMonoid H) with
    mul_left_cancel := fun _ _ _ e => Subtype.ext (mul_left_cancel (congrArg Subtype.val e)) }
  rcases mul_eq_zero.mp he with rfl|rfl
  · exact Or.inl fun n => (hx n).symm.trans (map_zero _)
  exact Or.inr fun n => (hy n).symm.trans (map_zero _)

theorem Exp.polynomial {u : ℕ → A → ℂ} (hu : ∀ i, Exp H (fun n => u n i))
    (p : MvPolynomial A ℂ) : Exp H (fun n => MvPolynomial.eval (u n) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact .const _ _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,MvPolynomial.eval_X]; exact hp.mul (hu i)

end Holant.Words

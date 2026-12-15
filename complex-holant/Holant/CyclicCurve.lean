import Holant.ComplexPowers
import Holant.Polarize
import Holant.ConeField

/-!
# Product powers at an adjoint-stable object

An entire interpolation of integer powers is enough to polarize the
positive definite test. This gives the conclusion at a specified
exponent directly, without using tangent spaces of algebraic groups.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

theorem PolyFn.neg {U : Type*} {I : Type} {c : U → I → ℂ} {f : U → ℂ} (h : PolyFn c f) :
    PolyFn c (fun x => -f x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨-p,fun x => by rw [map_neg,hp]⟩

theorem PolyFn.sub {U : Type*} {I : Type} {c : U → I → ℂ} {f g : U → ℂ}
    (h : PolyFn c f) (hg : PolyFn c g) : PolyFn c (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add hg.neg

variable {A B : Type} [Fintype A] [DecidableEq A] {H : Submonoid ℂˣ} {m : ℕ}
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {b : Bundle B}

namespace Words
variable {M : Sq A}

theorem matrix_curve [Monoid.FG H] [IsMulTorsionFree H] (hu : IsUnit M) (hs : Bases M m H) :
    ∃ F : ℂ → Sq A, F 0 = 1 ∧ F 1 = M^m ∧
      (∀ i j, Differentiable ℂ (fun t => F t i j)) ∧
      ∀ t, F t ∈ zClosure entries (Set.range fun n : ℕ => (M^m)^n) := by
  obtain ⟨d⟩ := has_logs H
  choose x hx using (fun i j => matrix_exp (H := H) hu (m := m) hs i j)
  let F (z : ℂ) : Sq A := Matrix.of fun i j => d.value z (x i j)
  have he (n : ℕ) : F n = (M^m)^n := by ext i j; simp only [F,of_apply,d.nat,hx]
  refine ⟨F,by simpa using he 0,by simpa using he 1,fun i j => d.entire (x i j),?_⟩
  intro t p hp
  refine d.in_closure (fun i : A × A => x i.1 i.2) t p ?_
  rintro _ ⟨n,rfl⟩
  simp only [hx]
  exact hp _ (Set.mem_range_self n)

end Words
open Replica Words

variable {M : Sq A} [Monoid.FG H] [IsMulTorsionFree H]

theorem Replica.ConeMap.identity (h : ConeMap k Γ a a M) (hu : IsUnit M) :
    ConeMap k Γ a a 1 := by
  have hh := h.mul (h.inverse hu)
  rwa [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)] at hh

theorem Replica.ConeMap.pow_nat (h : ConeMap k Γ a a M) (hu : IsUnit M) (n : ℕ) :
    ConeMap k Γ a a (M^n) := by
  cases n with
  | zero => rw [pow_zero]; exact h.identity hu
  | succ n => exact h.pow n

theorem Replica.ConeMap.polarize (h : ConeMap k Γ a a M) (hu : IsUnit M)
    (hs : Bases M m H) (hg : StableCones k Γ)
    {p : Sq A → ℂ} (hp : PolyFn entries p)
    (he : ∀ X : Sq A, ConeMap k Γ a a X → X.PosDef → p X = 0) : p (M^m) = 0 := by
  obtain ⟨F,h₀,h₁,hf,hc⟩ := matrix_curve hu hs
  have ht (z) : ConeMap k Γ a a (F z) := by
    intro q hq
    apply hc z q
    rintro _ ⟨n,rfl⟩
    dsimp only
    rw [← pow_mul]
    exact h.pow_nat hu (m*n) q hq
  have hd : PolyFn entries (fun N : Sq A => N.det) :=
    PolyFn.det fun i j => PolyFn.var entries (i,j)
  have hv := Words.polarize hf (hd.mul hp) (fun z => by
    by_cases hz : IsUnit (F z)
    · rw [he _ (((ht z).adjoint hg).mul (ht z))
        (PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit hz)),mul_zero]
    · rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not] at hz
      rw [det_mul,hz,mul_zero,zero_mul])
  rw [h₀,h₁,conjTranspose_one,Matrix.one_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left ((isUnit_iff_isUnit_det _).mp (hu.pow m)).ne_zero

variable [Fintype B] [DecidableEq B] [IsAlgClosed k] [ConjField k]

theorem NoQ.product_power (hq : NoQ k Γ) (hk : Γ.over k) (hg : StableCones k Γ)
    {X : Sq (A × B)} (h : ConeMap k Γ (a ⊙ₕ b) (a ⊙ₕ b) X) (hu : IsUnit X)
    (hs : Bases X m H) : Factors (A := A) (B := B) (R := ℂ) (X^m) := by
  apply (factors_iff_minorLaw _).mpr
  intro i l j t p r q u
  apply sub_eq_zero.mp
  have hv (i j : A × B) : PolyFn entries (fun X : Sq (A × B) => X i j) :=
    PolyFn.var _ (i,j)
  exact h.polarize hu hs hg (((hv (i,l) (j,t)).mul (hv (p,r) (q,u))).sub
    ((hv (i,r) (j,u)).mul (hv (p,l) (q,t)))) fun _ hc hd =>
      sub_eq_zero.mpr ((factors_iff_minorLaw _).mp (hq.cone_pd hk hc hd) i l j t p r q u)

end Holant

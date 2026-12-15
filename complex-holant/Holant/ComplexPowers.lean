import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Holant.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.MonoidLocalization.Finite

/-!
# Complex interpolation of exponential polynomials

Choose compatible logarithms by lifting a homomorphism from a free
abelian group. Integer values then determine every polynomial identity
along the resulting entire matrix curve.
-/

open Algebra Polynomial
noncomputable section
namespace Holant.Words
open Classical

def exponentialUnits : ℂ →+ Additive ℂˣ :=
  MonoidHom.toAdditive (Units.liftRight Complex.expMonoidHom
    (fun z => Units.mk0 _ (Complex.exp_ne_zero z.toAdd)) (fun _ => rfl))

theorem exponentialUnits_surj : Function.Surjective exponentialUnits := by
  intro u
  exact ⟨Complex.log u.toMul.val,congrArg Additive.ofMul
    (Units.ext (Complex.exp_log u.toMul.ne_zero))⟩

variable {H : Submonoid ℂˣ}

structure Logs (H : Submonoid ℂˣ) where
  l : Additive H →+ ℂ
  good : ∀ a : H, Complex.exp (l (.ofMul a)) = base a

theorem lift_exp {G : Type} [AddCommGroup G] [Module.Free ℤ G] (g : G →+ Additive ℂˣ) :
    ∃ L : G →+ ℂ, exponentialUnits.comp L = g := by
  obtain ⟨L,hL⟩ := Module.projective_lifting_property exponentialUnits.toIntLinearMap
    g.toIntLinearMap exponentialUnits_surj
  exact ⟨L.toAddMonoidHom,DFunLike.ext _ _ (LinearMap.congr_fun hL)⟩

theorem has_logs (H : Submonoid ℂˣ) [Monoid.FG H] [IsMulTorsionFree H] :
    Nonempty (Logs H) := by
  let f := MonoidHom.toAdditive H.subtype
  let g := GrothendieckAddGroup.lift f
  obtain ⟨L,hL⟩ := lift_exp g
  have he : g.comp GrothendieckAddGroup.of = f := GrothendieckAddGroup.lift.symm_apply_apply f
  refine ⟨L.comp GrothendieckAddGroup.of,fun a => ?_⟩
  have hh := DFunLike.congr_fun hL (GrothendieckAddGroup.of (.ofMul a))
  have hv := DFunLike.congr_fun he (.ofMul a)
  have hc : exponentialUnits ((L.comp GrothendieckAddGroup.of) (.ofMul a)) = f (.ofMul a) :=
    hh.trans hv
  exact congrArg (fun z : Additive ℂˣ => z.toMul.val) hc

namespace Logs
variable (d : Logs H)

def exponent (t : ℂ) : H →* ℂ where
  toFun a := Complex.exp (t * d.l (.ofMul a))
  map_mul' x y := by
    rw [ofMul_mul,map_add,mul_add,Complex.exp_add]
  map_one' := by simp

def value (t : ℂ) : ExpAlg H →+* ℂ :=
  MonoidAlgebra.liftNCRingHom (evalRingHom t) (d.exponent t) (fun _ _ => Commute.all _ _)

theorem nat (n : ℕ) : d.value (n : ℂ) = atNat (H := H) n := by
  have he : d.exponent (n : ℂ) = exponential H n := by
    ext a
    change Complex.exp (↑n * _) = base a^n
    rw [Complex.exp_nat_mul,d.good]
  unfold value atNat
  simp only [he]

theorem single (a : H) (p : ℂ[X]) (t : ℂ) :
    d.value t (MonoidAlgebra.single a p) =
      p.eval t * Complex.exp (t * d.l (.ofMul a)) := by
  rw [value,MonoidAlgebra.liftNCRingHom_single]
  rfl

theorem entire (x : ExpAlg H) : Differentiable ℂ (fun t => d.value t x) := by
  rw [← x.sum_coeff_single,Finsupp.sum]
  simp only [map_sum,single]
  apply Differentiable.fun_sum
  intro a _
  exact (Polynomial.differentiable _).fun_mul
    (((differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).fun_mul (differentiable_const _)).cexp)

def constant (H : Submonoid ℂˣ) (z : ℂ) : ExpAlg H := MonoidAlgebra.single 1 (C z)

theorem scalar (t z : ℂ) : d.value t (constant H z) = z := by
  simp [constant,single]

theorem agrees {I : Type} (x : I → ExpAlg H) (p : MvPolynomial I ℂ) :
    ∃ r : ExpAlg H, ∀ t : ℂ, d.value t r = MvPolynomial.eval (fun i => d.value t (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨constant H a,fun t => by rw [scalar,MvPolynomial.eval_C]⟩
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    exact ⟨r+s,fun t => by rw [map_add,hr,hs,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨r,hr⟩ := hp
    exact ⟨r*x i,fun t => by rw [map_mul,hr,map_mul,MvPolynomial.eval_X]⟩

theorem in_closure {I : Type} (x : I → ExpAlg H) (t : ℂ) :
    (fun i => d.value t (x i)) ∈
      zClosure id (Set.range fun n : ℕ => fun i => atNat n (x i)) := by
  intro p hp
  obtain ⟨r,hr⟩ := d.agrees x p
  have hv : r = 0 := by
    refine detected _ fun n => ?_
    rw [← d.nat,hr,d.nat]
    exact hp _ (Set.mem_range_self n)
  exact (hr t).symm.trans (by rw [hv,map_zero])

end Logs
end Holant.Words

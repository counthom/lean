import Holant.InvertibleCone
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# A one-variable polarization principle

The curve may be singular at some parameters. Restrict its Gram matrix
to the vertical line through 1/2, then continue both factors holomorphically
to the endpoint 1. The reflected parameter at that endpoint is 0.
-/

open Matrix Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace Holant
open Classical

variable {A : Type}

theorem PolyFn.entire {I : Type} {U : Type*} {c : U → I → ℂ} {f : U → ℂ}
    (h : PolyFn c f) {g : ℂ → U} (hg : ∀ i, Differentiable ℂ (fun t => c (g t) i)) :
    Differentiable ℂ (fun t => f (g t)) := by
  obtain ⟨p,hp⟩ := h
  have he : (fun t => f (g t)) = fun t => MvPolynomial.eval (c (g t)) p :=
    funext fun _ => (hp _).symm
  rw [he]
  clear he hp
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p i hp => simp only [map_mul,MvPolynomial.eval_X]; exact hp.fun_mul (hg i)

namespace Words

theorem entire_zero {f : ℂ → ℂ} (h : Differentiable ℂ f) (hr : ∀ t : ℝ, f t = 0) : f = 0 := by
  have hd : AnalyticOnNhd ℂ f Set.univ := fun z _ => h.analyticAt z
  have he : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    have hu := Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := {0}ᶜ)
    have hm : Set.MapsTo Complex.ofReal ({0}ᶜ : Set ℝ) ({0}ᶜ : Set ℂ) := by
      intro x hx
      simpa using hx
    simpa using hu.tendsto_nhdsWithin hm
  exact hd.eq_of_frequently_eq (analyticOnNhd_const (v := (0 : ℂ)))
    (he.frequently (Eventually.frequently (Eventually.of_forall hr)))

def mid (w : ℂ) := (1 + Complex.I * w) / 2

theorem mid_entire : Differentiable ℂ mid := by unfold mid; fun_prop

theorem reflected {f : ℂ → ℂ} (h : Differentiable ℂ f) :
    Differentiable ℂ (fun z => star (f (star z))) := by
  intro z
  exact differentiableAt_conj_conj_iff.mpr (h _)

theorem polarize [Fintype A] {F : ℂ → Sq A}
    (hf : ∀ i j, Differentiable ℂ (fun t => F t i j)) {p : Sq A → ℂ}
    (hp : PolyFn entries p) (h : ∀ z, p ((F z)ᴴ * F z) = 0) :
    p ((F 0)ᴴ * F 1) = 0 := by
  let G (z : ℂ) := F (mid z)
  have hg (i j : A) : Differentiable ℂ (fun t => G t i j) := (hf i j).comp mid_entire
  let Y (z : ℂ) := (G (star z))ᴴ * G z
  have hy (i : A × A) : Differentiable ℂ (fun t => entries (Y t) i) := by
    simp only [entries,Y,mul_apply,conjTranspose_apply]
    apply Differentiable.fun_sum
    intro j _
    exact (reflected (hg j i.1)).fun_mul (hg j i.2)
  have he := entire_zero (hp.entire (g := Y) hy) (fun t => by simpa [Y,G] using h (mid t))
  have hl : mid (star (-Complex.I)) = 0 := by
    simp [mid,Complex.I_mul_I]
  have hr : mid (-Complex.I) = 1 := by
    simp [mid,Complex.I_mul_I]
  have hu := congrFun he (-Complex.I)
  simpa only [Y,G,hl,hr,Pi.zero_apply] using hu

end Words
end Holant

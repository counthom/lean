import Holant.Realign
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Interface check between the portable lemmas and complex matrices. -/
namespace Holant
variable {A B U : Type}

theorem kronecker_iff_minors (G : Matrix (A × B) (A × B) ℂ) :
    (∃ (L : Matrix A A ℂ) (M : Matrix B B ℂ), G = Matrix.kronecker L M) ↔
      MinorLaw (R := ℂ) (A := A) (B := B) G := by
  refine Iff.trans ?_ (factors_iff_minorLaw (A := A) (B := B) (R := ℂ) (fun x y => G x y))
  constructor
  · rintro ⟨L, M, rfl⟩
    exact ⟨L, M, fun _ _ _ _ => rfl⟩
  · rintro ⟨L, M, h⟩
    refine ⟨Matrix.of L, Matrix.of M, Matrix.ext ?_⟩
    exact fun x y => h x.1 x.2 y.1 y.2

theorem unswap_isHermitian (S : Type) [DecidableEq S] (K : Matrix (U × U) (U × U) ℂ)
    (h : StarPreserving (U := U) (R := ℂ) star K) :
    (Matrix.of (unswap S (U := U) (R := ℂ) K)).IsHermitian := by
  exact Matrix.IsHermitian.ext (unswap_hermitian star (star_zero ℂ) h)

end Holant

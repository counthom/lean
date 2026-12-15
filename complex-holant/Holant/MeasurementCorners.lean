import Holant.MeasurementSupported
import Holant.MeasurementMixed

/-!
# Several sectors in an ambient type

The coordinates of the sectors need not be orthogonal or defined over
the coefficient field. Only a left inverse on each image and disjointness
of different sectors enter the trace and mixed-resolution arguments.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {W B : Type} {D G : B → Type}
  [Fintype W] [∀ b, DecidableEq (D b)]

structure Corners (W : Type) (D : B → Type) [Fintype W] [∀ b, DecidableEq (D b)] where
  put : ∀ b, Matrix W (D b) ℂ
  read : ∀ b, Matrix (D b) W ℂ
  same : ∀ b, read b * put b = 1
  other : ∀ b c, b ≠ c → read b * put c = 0

namespace Corners
variable [∀ b, Fintype (D b)] (S : Corners W D)

def into (b : B) (X : Sq (D b)) : Sq W := S.put b * X * S.read b

theorem into_mul (b : B) (X Y : Sq (D b)) :
    S.into b X * S.into b Y = S.into b (X * Y) := by
  rw [into, into, into, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc (S.put b * X), S.same, Matrix.mul_one, Matrix.mul_assoc (S.put b)]

theorem into_zero (b : B) : S.into b 0 = 0 := by
  rw [into, Matrix.mul_zero, Matrix.zero_mul]

theorem into_other {b c : B} (h : b ≠ c) (X : Sq (D b)) (Y : Sq (D c)) :
    S.into b X * S.into c Y = 0 := by
  rw [into, into, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc (S.put b * X), S.other _ _ h, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

theorem into_trace (b : B) (X : Sq (D b)) : (S.into b X).trace = X.trace := by
  rw [into, trace_mul_comm, ← Matrix.mul_assoc, S.same, Matrix.one_mul]

theorem into_smul (b : B) (c : ℂ) (X : Sq (D b)) : S.into b (c • X) = c • S.into b X := by
  rw [into, into, Matrix.mul_smul, Matrix.smul_mul]

theorem into_sum {I : Type} [Fintype I] (b : B) (X : I → Sq (D b)) :
    S.into b (∑ i, X i) = ∑ i, S.into b (X i) := by
  simp only [into, Matrix.mul_sum, Matrix.sum_mul]

theorem into_injective (b : B) : Function.Injective (S.into b) := by
  have he (X : Sq (D b)) : S.read b * S.into b X * S.put b = X := by
    rw [into, ← Matrix.mul_assoc, ← Matrix.mul_assoc, S.same, Matrix.one_mul,
      Matrix.mul_assoc, S.same, Matrix.mul_one]
  exact Function.LeftInverse.injective (f := S.into b) (g := fun M => S.read b * M * S.put b) he

theorem resolution [Fintype B] [∀ b, Fintype (G b)] {P : ∀ b, G b → Sq (D b)}
    (h : ∀ b, Resolution (P b)) :
    PartialResolution (fun x : Σ b, G b => S.into x.1 (P x.1 x.2)) := by
  constructor
  · rintro ⟨b, g⟩
    change S.into b (P b g) * S.into b (P b g) = _
    rw [S.into_mul, ((h b).idempotent g).eq]
  · rintro ⟨b, g⟩ ⟨c, t⟩ hn
    by_cases he : b = c
    · subst c
      have hh : g ≠ t := fun ht => hn (by rw [ht])
      rw [S.into_mul, (h b).disjoint _ _ hh, S.into_zero]
    · exact S.into_other he _ _
  · rintro ⟨b, g⟩
    rw [S.into_trace, (h b).trace_one]

theorem total [Fintype B] [∀ b, Fintype (G b)] {P : ∀ b, G b → Sq (D b)}
    (h : ∀ b, Resolution (P b)) :
    (∑ x : Σ b, G b, S.into x.1 (P x.1 x.2)) = ∑ b, S.into b 1 := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [← S.into_sum, (h b).complete]

variable [∀ b, Group (G b)] [∀ b, Fintype (G b)]
  (P : ∀ b, RaySystem (G b) (D b))

def letter (x : Σ b, G b) := S.into x.1 ((P x.1).U x.2).val
def partner (x : Σ b, G b) := S.into x.1 (((P x.1).U x.2)⁻¹).val
def paired (x : Σ b, G b) := S.letter P x ⊗ₖ S.partner P x
def mixed (x : Σ b, G b) :=
  (Fintype.card (D x.1) : ℂ)⁻¹ • uncouple (S.paired P x)

theorem inverse (x : Σ b, G b) :
    S.letter P x * S.partner P x = S.into x.1 1 := by
  rw [letter, partner, S.into_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem inverse' (x : Σ b, G b) :
    S.partner P x * S.letter P x = S.into x.1 1 := by
  rw [letter, partner, S.into_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem single_trace (x : Σ b, G b) :
    crossed (S.paired P x) = Fintype.card (D x.1) := by
  rw [paired, crossed_kronecker, S.inverse, S.into_trace, Matrix.trace_one]

theorem product_trace (b : B) (g t : G b) :
    crossed (S.paired P ⟨b, g⟩ * S.paired P ⟨b, t⟩) =
      crossed (gateOf ((P b).U g) * gateOf ((P b).U t)) := by
  simp only [paired, letter, partner, gateOf, ← mul_kronecker_mul, crossed_kronecker,
    S.into_mul, S.into_trace]

theorem other_trace (x y : Σ b, G b) (h : x.1 ≠ y.1) :
    crossed (S.paired P x * S.paired P y) = 0 := by
  rw [paired, paired, ← mul_kronecker_mul, crossed_kronecker, letter, letter,
    S.into_other h, Matrix.zero_mul, trace_zero]

theorem orthogonal {x y : Σ b, G b} (h : x ≠ y) :
    (S.partner P x * S.letter P y).trace = 0 := by
  rcases x with ⟨b, g⟩
  rcases y with ⟨c, t⟩
  by_cases he : b = c
  · subst c
    have hh : t ≠ g := fun ht => h (by rw [ht])
    rw [partner, letter, S.into_mul, S.into_trace, trace_mul_comm,
      (P b).trace_orthogonal hh]
  · rw [partner, letter, S.into_other he, trace_zero]

end Corners
end
end Holant.Measurement

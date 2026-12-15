import Holant.MeasurementUniform

/-!
# Multiplying the two factor alphabets

One family is supported on the refined sectors. The second need only
restrict correctly to each such sector, so the same old label may serve
several different refined sectors. A single physical product with
independent labels presents the whole disjoint union of product groups.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

section
variable {D T G H : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]

def tensorUnit (M : RayMatrix D) (N : RayMatrix T) : RayMatrix (D × T) where
  val := M.val ⊗ₖ N.val
  inv := (M⁻¹).val ⊗ₖ (N⁻¹).val
  val_inv := by
    rw [← mul_kronecker_mul, ← Units.val_mul, ← Units.val_mul,
      mul_inv_cancel, mul_inv_cancel, Units.val_one, Units.val_one, one_kronecker_one]
  inv_val := by
    rw [← mul_kronecker_mul, ← Units.val_mul, ← Units.val_mul,
      inv_mul_cancel, inv_mul_cancel, Units.val_one, Units.val_one, one_kronecker_one]

variable [Group G] [Fintype G] [Group H] [Fintype H]

def RaySystem.product (P : RaySystem G D) (Q : RaySystem H T) :
    RaySystem (G × H) (D × T) where
  U x := tensorUnit (P.U x.1) (Q.U x.2)
  one := by
    apply Units.ext
    simp [tensorUnit, P.one, Q.one]
  projective x y := by
    refine ⟨P.factor x.1 y.1 * Q.factor x.2 y.2, ?_⟩
    apply Units.ext
    rw [Units.val_mul, scale_val_mul, Units.val_mul]
    change ((P.U x.1).val ⊗ₖ (Q.U x.2).val) * ((P.U y.1).val ⊗ₖ (Q.U y.2).val) = _
    rw [← mul_kronecker_mul, ← Units.val_mul, ← Units.val_mul, P.mul, Q.mul,
      scale_val_mul, scale_val_mul, smul_kronecker, kronecker_smul, smul_smul]
    rfl
  trace_zero x hx := by
    change ((P.U x.1).val ⊗ₖ (Q.U x.2).val).trace = _
    rw [trace_kronecker]
    by_cases he : x.1 = 1
    · have hh : x.2 ≠ 1 := fun ht => hx (Prod.ext he ht)
      rw [Q.trace_zero _ hh, mul_zero]
    · rw [P.trace_zero _ he, zero_mul]
  size := by rw [Fintype.card_prod, Fintype.card_prod, P.size, Q.size, mul_pow]

end

namespace Corners
variable {W B I L : Type} {D T G H : B → Type}
  [Fintype W] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]
  [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)]
  [∀ b, Fintype (G b)] [∀ b, Group (G b)]
  [∀ b, Fintype (H b)] [∀ b, Group (H b)]
  (S : Corners W (fun b => D b × T b))
  (P : ∀ b, RaySystem (G b) (D b)) (Q : ∀ b, RaySystem (H b) (T b))

def leftPair (x : Σ b, G b) : Sq (W × W) :=
  S.into x.1 (((P x.1).U x.2).val ⊗ₖ 1) ⊗ₖ S.into x.1 ((((P x.1).U x.2)⁻¹).val ⊗ₖ 1)

def rightPair (b : B) (y : H b) : Sq (W × W) :=
  S.into b (1 ⊗ₖ ((Q b).U y).val) ⊗ₖ S.into b (1 ⊗ₖ (((Q b).U y)⁻¹).val)

def matchPair (b : B) : Sq (W × W) := S.into b 1 ⊗ₖ S.into b 1

theorem left_match (x : Σ b, G b) :
    S.leftPair P x * S.matchPair x.1 = S.leftPair P x := by
  rw [leftPair, matchPair, ← mul_kronecker_mul, S.into_mul, S.into_mul,
    Matrix.mul_one, Matrix.mul_one]

theorem paired_product (b : B) (g : G b) (h : H b) :
    S.leftPair P ⟨b, g⟩ * S.rightPair Q b h =
      S.paired (G := fun b => G b × H b) (fun b => (P b).product (Q b)) ⟨b, g, h⟩ := by
  simp only [leftPair, rightPair, ← mul_kronecker_mul, S.into_mul, Matrix.mul_one, Matrix.one_mul]
  rfl

variable {X : I → Sq (W × W)} {Y : L → Sq (W × W)}

theorem present_product (hx : Presents X (S.leftPair P))
    (hy : ∀ b, Presents (fun l => S.matchPair b * Y l) (S.rightPair Q b)) :
    Presents (fun z : I × L => X z.1 * Y z.2)
      (S.paired (G := fun b => G b × H b) (fun b => (P b).product (Q b))) := by
  constructor
  · rintro ⟨i, l⟩
    rcases hx.valid i with hz|⟨⟨b, g⟩, hg⟩
    · exact Or.inl (by rw [hz, Matrix.zero_mul])
    · rw [hg, ← S.left_match P ⟨b, g⟩, Matrix.mul_assoc]
      rcases (hy b).valid l with hh|⟨y, he⟩
      · exact Or.inl (by rw [hh, Matrix.mul_zero])
      · exact Or.inr ⟨⟨b, g, y⟩, by rw [he, S.paired_product]⟩
  · rintro ⟨b, g, h⟩
    obtain ⟨i, hi⟩ := hx.full ⟨b, g⟩
    obtain ⟨l, hl⟩ := (hy b).full h
    exact ⟨(i,l), by rw [hi, ← S.left_match P ⟨b, g⟩, Matrix.mul_assoc, hl, S.paired_product]⟩

end Corners
end
end Holant.Measurement

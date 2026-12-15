import Holant.MeasurementActive

/-!
# Refined product coordinates

The first-factor frames split one original sector into its distinct active
blocks. The second-factor operators restrict without any change of their
labels. All equalities are in the ambient physical matrix algebra.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {W B I : Type} {D T : B → Type}

abbrev Pieces (P : ∀ b, I → Sq (D b)) := Σ b, Active (P b)

namespace Corners
variable [Fintype W] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]
  [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)]
  (S : Corners W (fun b => D b × T b))
  {P : ∀ b, I → Sq (D b)} (hp : ∀ b, Blocks (P b) 1)
  {U : Pieces P → Type} [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)]
  {L : ∀ x : Pieces P, Matrix (D x.1) (U x) ℂ}
  (hf : ∀ x, Frame (L x)) (he : ∀ x, L x * (L x)ᴴ = x.2.val)

def refined : Corners W (fun x : Pieces P => U x × T x.1) where
  put x := S.put x.1 * (L x ⊗ₖ 1)
  read x := ((L x)ᴴ ⊗ₖ 1) * S.read x.1
  same x := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (S.read x.1), S.same, Matrix.mul_one,
      ← mul_kronecker_mul, (hf x).eq, Matrix.mul_one, one_kronecker_one]
  other x y hn := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (S.read x.1)]
    by_cases h : x.1 = y.1
    · rcases x with ⟨b, i⟩
      rcases y with ⟨c, j⟩
      change b = c at h
      subst c
      have hh : i ≠ j := fun hij => hn (by rw [hij])
      have ho : (L ⟨b,i⟩)ᴴ * L ⟨b,j⟩ = 0 := by
        apply (hf ⟨b,i⟩).orth (hf ⟨b,j⟩)
        rw [he, he]
        exact (hp b).active_orthogonal hh
      rw [S.same, Matrix.mul_one, ← mul_kronecker_mul, ho, zero_kronecker]
    · rw [S.other _ _ h, Matrix.mul_zero, Matrix.zero_mul]

theorem refined_into (x : Pieces P) (M : Sq (U x)) (N : Sq (T x.1)) :
    (S.refined hp hf he).into x (M ⊗ₖ N) =
      S.into x.1 ((L x * M * (L x)ᴴ) ⊗ₖ N) := by
  simp only [into, refined]
  rw [Matrix.mul_assoc (S.put x.1), ← mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc (S.put x.1), ← mul_kronecker_mul, Matrix.mul_one]

theorem refined_right (x : Pieces P) (N : Sq (T x.1)) :
    (S.refined hp hf he).into x (1 ⊗ₖ N) = S.into x.1 (x.2.val ⊗ₖ N) := by
  rw [S.refined_into, Matrix.mul_one, he]

theorem refined_projector (x : Pieces P) :
    (S.refined hp hf he).into x 1 = S.into x.1 (x.2.val ⊗ₖ 1) := by
  simpa only [one_kronecker_one] using S.refined_right hp hf he x 1

theorem refined_total [Fintype B] [Fintype I] :
    (∑ x, (S.refined hp hf he).into x 1) = ∑ b, S.into b 1 := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [S.refined_projector]
  rw [← S.into_sum]
  congr 1
  have hh : (∑ i : Active (P b), i.val ⊗ₖ (1 : Sq (T b))) =
      (∑ i : Active (P b), i.val) ⊗ₖ (1 : Sq (T b)) := by
    ext x y
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  rw [hh, (hp b).active_total, one_kronecker_one]

theorem refined_match (x : Pieces P) :
    (S.refined hp hf he).matchPair x * S.matchPair x.1 = (S.refined hp hf he).matchPair x := by
  rw [matchPair, matchPair, S.refined_projector, ← mul_kronecker_mul,
    S.into_mul, Matrix.mul_one]

variable {H : B → Type} [∀ b, Fintype (H b)] [∀ b, Group (H b)]
  (Q : ∀ b, RaySystem (H b) (T b))

theorem refined_pair (x : Pieces P) (y : H x.1) :
    (S.refined hp hf he).matchPair x * S.rightPair Q x.1 y =
      (S.refined hp hf he).rightPair (H := fun x => H x.1) (fun x => Q x.1) x y := by
  simp only [matchPair, rightPair, S.refined_projector, S.refined_right,
    ← mul_kronecker_mul, S.into_mul, Matrix.mul_one, Matrix.one_mul]

theorem refined_presents {J : Type} {Y : J → Sq (W × W)}
    (hy : ∀ b, Presents (fun l => S.matchPair b * Y l) (S.rightPair Q b)) (x : Pieces P) :
    Presents (fun l => (S.refined hp hf he).matchPair x * Y l)
      ((S.refined hp hf he).rightPair (H := fun x => H x.1) (fun x => Q x.1) x) := by
  constructor
  · intro j
    rw [← S.refined_match hp hf he x, Matrix.mul_assoc]
    rcases (hy x.1).valid j with hz|⟨g, hg⟩
    · exact Or.inl (by rw [hz, Matrix.mul_zero])
    · exact Or.inr ⟨g, by rw [hg, S.refined_pair]⟩
  · intro g
    obtain ⟨j, hj⟩ := (hy x.1).full g
    exact ⟨j, by rw [← S.refined_match hp hf he x, Matrix.mul_assoc, hj, S.refined_pair]⟩

end Corners
end
end Holant.Measurement

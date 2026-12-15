import Holant.MeasurementNoQ
import Holant.MeasurementWordTests

/-!
# Classical table inputs for the product and Gram arguments

The two nonnegative tables for a word family read the squared norm of
a trace and the same squared norm summed over one independent continuation.
They suffice for both the absolute row test and the projected support test.
Each fixed length may use a different classical label type and an extended
menu on which the same exclusion holds.
-/

namespace Holant.Measurement
open Matrix
open scoped ComplexOrder Pointwise
noncomputable section

variable {I A D : Type} [Fintype I] [Nonempty I] [Fintype D]
variable {k : Subfield ℂ} {Γ : Menu} {n : ℕ} {a : Bundle A} {p : I → Sq A}

def normTable (T : Sq D) (W : I → Sq D) : Sq I :=
  Matrix.of fun x y => ((‖(T * (W x * W y)).trace‖ ^ 2 : ℝ) : ℂ)

def continuationTable (T : Sq D) (W : I → Sq D) : Sq I :=
  Matrix.of fun x y => ∑ z, ((‖(T * (W x * W y * W z)).trace‖ ^ 2 : ℝ) : ℂ)

variable {T : Sq D} {W : I → Sq D}

omit [Fintype I] [Nonempty I] in
theorem normTable_nonnegative (T : Sq D) (W : I → Sq D) (i j : I) :
    0 ≤ normTable T W i j := Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩

omit [Nonempty I] in
theorem continuationTable_nonnegative (T : Sq D) (W : I → Sq D) (i j : I) :
    0 ≤ continuationTable T W i j :=
  Finset.sum_nonneg fun _ _ => Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩

omit [Fintype I] [Nonempty I] in
theorem normTable_ne_zero {x y : I} :
    normTable T W x y ≠ 0 ↔ (T * (W x * W y)).trace ≠ 0 := by
  simp [normTable]

omit [Nonempty I] in
theorem continuationTable_ne_zero {x y : I} :
    continuationTable T W x y ≠ 0 ↔ Supported T (Set.range W) (W x) (W y) := by
  have hn (z : I) (_ : z ∈ Finset.univ) :
      0 ≤ ((‖(T * (W x * W y * W z)).trace‖ ^ 2 : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩
  rw [continuationTable, of_apply, Ne, Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro h
    by_contra he
    apply h
    intro z _
    have hz : (T * (W x * W y * W z)).trace = 0 := by
      by_contra hh
      exact he ⟨W z, ⟨z, rfl⟩, hh⟩
    simp [hz]
  · rintro ⟨_, ⟨z, rfl⟩, hz⟩ hh
    exact hz (by simpa using hh z (Finset.mem_univ _))


theorem absolute_of_normTable (h : Labels k Γ n a p) (hq : NoQ k Γ)
    (ht : ClassicalTable k Γ n (normTable T W)) : AbsoluteRows T (Set.range W) := by
  classical
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hx hy
  have he := row_minor h hq ht (normTable_nonnegative _ _) x y u
    (normTable_ne_zero.mpr hx) (normTable_ne_zero.mpr hy) v
  apply (pow_left_inj₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by decide : 2 ≠ 0)).mp
  rw [mul_pow, mul_pow]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  exact he

theorem rectangular_of_continuationTable (h : Labels k Γ n a p) (hq : NoQ k Γ)
    (ht : ClassicalTable k Γ n (continuationTable T W)) :
    Rectangular T (Set.range W) := by
  classical
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hx hy hz
  have he := row_minor h hq ht (continuationTable_nonnegative _ _) x y u
    (continuationTable_ne_zero.mpr hx) (continuationTable_ne_zero.mpr hy) v
  apply continuationTable_ne_zero.mp
  intro hn
  rw [hn, mul_zero] at he
  exact mul_ne_zero (continuationTable_ne_zero.mpr hy) (continuationTable_ne_zero.mpr hz)
    he.symm

/-- Availability statement about two particular nonnegative tables. -/
def WordReadings (T : Sq D) (L : Set (Sq D)) : Prop :=
  ∃ (I A : Type) (_ : Fintype I) (_ : Nonempty I) (W : I → Sq D)
    (k : Subfield ℂ) (Γ : Menu) (n : ℕ) (a : Bundle A) (p : I → Sq A),
    Set.range W = L ∧ Labels k Γ n a p ∧ NoQ k Γ ∧
    ClassicalTable k Γ n (normTable T W) ∧ ClassicalTable k Γ n (continuationTable T W)

variable [DecidableEq D]

theorem wordTests_of_readings {F S : Set (Sq D)} (hf : 1 ∈ F) (hs : 1 ∈ S)
    (hsep : ∀ X ∈ Algebra.adjoin ℂ F, (∀ T ∈ S, (T * X).trace = 0) → X = 0)
    (ht : ∀ T ∈ S, ∀ n : ℕ, WordReadings T (F ^ n)) : WordTests F S where
  letter := hf
  tester := hs
  separates := hsep
  absolute T hT n := by
    obtain ⟨I, A, _, _, W, k, Γ, r, a, p, hw, h, hq, hm, _⟩ := ht T hT n
    rw [← hw]
    exact absolute_of_normTable h hq hm
  rectangle T hT n := by
    obtain ⟨I, A, _, _, W, k, Γ, r, a, p, hw, h, hq, _, hm⟩ := ht T hT n
    rw [← hw]
    exact rectangular_of_continuationTable h hq hm

/-- Classical availability of one Gram table, with its label operations. -/
def GramReading (M : I → Sq D) : Prop :=
  ∃ (A : Type) (k : Subfield ℂ) (Γ : Menu) (n : ℕ) (a : Bundle A) (p : I → Sq A),
    Labels k Γ n a p ∧ NoQ k Γ ∧ ClassicalTable k Γ n (gramTable M)

omit [DecidableEq D] in
theorem GramReading.test {M : I → Sq D} (h : GramReading M) : GramTest M := by
  classical
  obtain ⟨_, _, _, _, _, _, hp, hq, ht⟩ := h
  exact gramTest_of_noQ hp hq ht

def LevelReadings (M : I → Sq D) (P : Sq D) : ℕ → Prop
  | 0 => GramReading (restrictTo P M) ∧ GramReading (fun i => (restrictTo P M i)ᴴ)
  | r + 1 => GramReading (restrictTo P M) ∧ ∀ i, LevelReadings M (nextBlock M P i) r

theorem LevelReadings.tested {M : I → Sq D} {P : Sq D} {r : ℕ}
    (h : LevelReadings M P r) : Tested M P r := by
  induction r generalizing P with
  | zero =>
    rw [LevelReadings] at h
    exact ⟨h.1.test, h.2.test⟩
  | succ r ih =>
    rw [LevelReadings] at h
    exact ⟨h.1.test, fun i => ih (h.2 i)⟩

end
end Holant.Measurement

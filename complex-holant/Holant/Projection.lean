import Holant.Normalize

/-!
# Orthogonal projections and spectral cuts

Taking a spectral projection respects rectangular intertwiners.
This will split the two sides at the same time.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} [Fintype A] [Fintype B] {p q r X : Sq A} {Y : Sq B}

structure OrthProj (p : Sq A) : Prop where
  herm : p.IsHermitian
  idem : p * p = p

theorem OrthProj.one [DecidableEq A] : OrthProj (1 : Sq A) := ⟨isHermitian_one, one_mul _⟩
theorem OrthProj.zero : OrthProj (0 : Sq A) := ⟨isHermitian_zero, zero_mul _⟩

theorem OrthProj.psd (h : OrthProj p) : p.PosSemidef := by
  have he := posSemidef_self_mul_conjTranspose p
  rwa [h.herm.eq, h.idem] at he

theorem OrthProj.tr_ne (h : OrthProj p) (hp : p ≠ 0) : p.trace ≠ 0 :=
  mt h.psd.trace_eq_zero_iff.mp hp

theorem OrthProj.reverse (h : OrthProj p) (g : OrthProj q) (e : p * q = q) : q * p = q := by
  simpa only [conjTranspose_mul, h.herm.eq, g.herm.eq] using congrArg Matrix.conjTranspose e

theorem OrthProj.orth (h : OrthProj p) (g : OrthProj q) (e : p * q = 0) : q * p = 0 := by
  simpa only [conjTranspose_mul, h.herm.eq, g.herm.eq, conjTranspose_zero] using
    congrArg Matrix.conjTranspose e

theorem OrthProj.sub (h : OrthProj p) (g : OrthProj q) (e : p * q = q) :
    OrthProj (p - q) := by
  refine ⟨h.herm.sub g.herm, ?_⟩
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h.idem, h.reverse g e, e, g.idem,
    sub_self, sub_zero]

theorem OrthProj.range (h : OrthProj p) {v : A → ℂ} :
    v ∈ LinearMap.range p.mulVecLin ↔ p *ᵥ v = v := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, h.idem]
  · exact fun he => ⟨v,he⟩

theorem OrthProj.rank_lt (h : OrthProj p) (g : OrthProj q)
    (e : p * q = q) (hne : q ≠ p) : q.rank < p.rank := by
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · rintro _ ⟨v,rfl⟩
    exact h.range.mpr (by rw [mulVecLin_apply, mulVec_mulVec, e])
  · intro he
    apply hne
    have eq : q * p = p := by
      apply Matrix.mulVec_injective
      funext v
      rw [← mulVec_mulVec]
      exact g.range.mp (he ⟨v,rfl⟩)
    exact (h.reverse g e).symm.trans eq

theorem under_trans (e : p * q = q) (f : q * r = r) : p * r = r := by
  calc p * r = p * (q * r) := by rw [f]
       _ = r := by rw [← Matrix.mul_assoc, e, f]

theorem orth_under (hp : OrthProj p) (hq : OrthProj q)
    (hep : p * q = q) (hpr : p * r = 0) : q * r = 0 := by
  rw [← hp.reverse hq hep, Matrix.mul_assoc, hpr, Matrix.mul_zero]

/- Pull a two-sided matrix identity into two independent unitary bases. -/
variable [DecidableEq A] [DecidableEq B]

theorem diagIn_intertwine {U : unitary (Sq A)} {V : unitary (Sq B)}
    {d : A → ℂ} {e : B → ℂ} {G : Matrix B A ℂ} :
    diagIn V e * G = G * diagIn U d ↔
    diagonal e * ((V : Sq B)ᴴ * G * (U : Sq A)) =
      ((V : Sq B)ᴴ * G * (U : Sq A)) * diagonal d := by
  have hv : (V : Sq B)ᴴ * (V : Sq B) = 1 := Unitary.coe_star_mul_self V
  have hu : (U : Sq A)ᴴ * (U : Sq A) = 1 := Unitary.coe_star_mul_self U
  have hv' : (V : Sq B) * (V : Sq B)ᴴ = 1 := Unitary.coe_mul_star_self V
  have hu' : (U : Sq A) * (U : Sq A)ᴴ = 1 := Unitary.coe_mul_star_self U
  simp only [diagIn, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  constructor
  · intro h
    have m := congrArg (fun T => (V : Sq B)ᴴ * T * (U : Sq A)) h
    simp only [← Matrix.mul_assoc, hv, Matrix.one_mul, Matrix.mul_assoc _ (U : Sq A)ᴴ
      (U : Sq A), hu, Matrix.mul_one] at m
    simpa only [Matrix.mul_assoc] using m
  · intro h
    have m := congrArg (fun T => (V : Sq B) * T * (U : Sq A)ᴴ) h
    simp only [← Matrix.mul_assoc, hv', Matrix.one_mul, Matrix.mul_assoc _ (U : Sq A)
      (U : Sq A)ᴴ, hu', Matrix.mul_one] at m
    simpa only [Matrix.mul_assoc] using m

theorem spectral_intertwine (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (f : ℝ → ℂ) {G : Matrix B A ℂ} (h : Y * G = G * X) :
    diagIn hy.eigenvectorUnitary (f ∘ hy.eigenvalues) * G =
      G * diagIn hx.eigenvectorUnitary (f ∘ hx.eigenvalues) := by
  have ex : X = diagIn hx.eigenvectorUnitary (fun i => ↑(hx.eigenvalues i)) :=
    hx.spectral_theorem
  have ey : Y = diagIn hy.eigenvectorUnitary (fun i => ↑(hy.eigenvalues i)) :=
    hy.spectral_theorem
  rw [ex, ey, diagIn_intertwine] at h
  rw [diagIn_intertwine]
  ext i j
  have he := congrArg (fun M => M i j) h
  simp only [diagonal_mul, mul_diagonal, Function.comp_apply] at he ⊢
  rw [mul_comm _ (f _)]
  rw [mul_comm _ (↑(hx.eigenvalues j) : ℂ)] at he
  rcases eq_or_ne (((hy.eigenvectorUnitary : Sq B)ᴴ * G * (hx.eigenvectorUnitary : Sq A)) i j) 0 with hz|hz
  · simp [hz]
  · rw [Complex.ofReal_injective (mul_right_cancel₀ hz he)]

def cut (hx : X.IsHermitian) (t : ℝ) :=
  diagIn hx.eigenvectorUnitary (fun i => if hx.eigenvalues i = t then 1 else 0)

theorem cut_proj (hx : X.IsHermitian) (t : ℝ) : OrthProj (cut hx t) := by
  refine ⟨(diagIn_psd _ _ ?_).isHermitian, ?_⟩
  · intro i
    split <;> simp
  rw [cut, diagIn_mul]
  congr 1
  funext i
  split <;> simp

theorem cut_ne_zero (hx : X.IsHermitian) (i : A) : cut hx (hx.eigenvalues i) ≠ 0 := by
  intro h
  unfold cut diagIn at h
  have h0 := (map_eq_zero_iff _ (Unitary.conjStarAlgAut ℂ (Sq A) hx.eigenvectorUnitary).injective).mp h
  have he := congrArg (fun T => T i i) h0
  simp at he

theorem cut_eigen (hx : X.IsHermitian) (t : ℝ) :
    X * cut hx t = (t : ℂ) • cut hx t := by
  have he : X = diagIn hx.eigenvectorUnitary (fun i => ↑(hx.eigenvalues i)) :=
    hx.spectral_theorem
  conv_lhs => arg 1; rw [he]
  rw [cut, diagIn_mul, diagIn, diagIn, ← map_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : hx.eigenvalues i = t <;> simp [hi]
  · simp [hij]

theorem cut_under (hx : X.IsHermitian) {t : ℝ} (ht : t ≠ 0) (h : p * X = X) :
    p * cut hx t = cut hx t := by
  apply smul_right_injective (M := Sq A) (Complex.ofReal_ne_zero.mpr ht)
  dsimp only
  rw [← Matrix.mul_smul, ← cut_eigen, ← Matrix.mul_assoc, h]

end Holant

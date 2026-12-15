import Holant.Support

/-!
# Simultaneous spectral substitutions on changing supports

Each label may have a different image dimension, even zero. The same
multiplicative function on the spectrum works in all the images.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A U : Type} [Fintype A] [Fintype U]
  {E : Matrix A U ℂ} {M N : Sq U}

def extendBy (E : Matrix A U ℂ) (M : Sq U) := E * M * Eᴴ

theorem Frame.extend_mul (e : Frame E) (M N : Sq U) :
    extendBy E M * extendBy E N = extendBy E (M * N) := by
  simp only [extendBy,Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E,e.eq,Matrix.one_mul]

theorem Frame.extend_pow [DecidableEq A] [DecidableEq U] (e : Frame E) (M : Sq U) (n : ℕ) :
    extendBy E M ^ (n + 1) = extendBy E (M ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ _ (n+1),ih,e.extend_mul,pow_succ _ (n+1)]

theorem SupportProjection.extend (h : SupportProjection M N) (e : Frame E) :
    SupportProjection (extendBy E M) (extendBy E N) := by
  obtain ⟨J,g⟩ := h.factors
  refine ⟨?_,by rw [e.extend_mul,h.idem],by rw [e.extend_mul,h.fixes],
    extendBy E J,by rw [e.extend_mul,g]⟩
  rw [IsHermitian,extendBy,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,h.hermitian.eq,Matrix.mul_assoc]

variable [DecidableEq A] [DecidableEq U]

theorem Frame.extend_reweight (e : Frame E) (φ : ℂ →*₀ ℂ)
    (u : unitary (Sq U)) (d : U → ℂ) (i j : A) :
    Reweight φ (fun n => (extendBy E (diagIn u d) ^ (n+1)) i j)
      (extendBy E (diagIn u (φ ∘ d)) i j) := by
  let V := E * (u : Sq U)
  have he (f : U → ℂ) : extendBy E (diagIn u f) i j =
      ∑ t, (V i t * star (V j t)) * f t := by
    have hh : extendBy E (diagIn u f) = V * diagonal f * Vᴴ := by
      simp only [extendBy,diagIn,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,V,
        conjTranspose_mul,Matrix.mul_assoc]
    rw [hh,mul_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [mul_diagonal,conjTranspose_apply]; ring
  refine ⟨U,inferInstance,fun t => V i t * star (V j t),d,?_,he _⟩
  intro n
  exact (congrArg (fun M : Sq A => M i j) ((e.extend_pow _ n).trans
    (congrArg (extendBy E) (diagIn_pow u d (n+1))))).trans (he _)

theorem Frame.extend_sqrt (e : Frame E) (h : M.PosSemidef) (i j : A) :
    Reweight (weight (1/2)) (fun n => (extendBy E M ^ (n+1)) i j)
      (extendBy E (CFC.sqrt M) i j) := by
  have g := e.extend_reweight (weight (1/2)) h.1.eigenvectorUnitary
    (fun p => ↑(h.1.eigenvalues p)) i j
  have hn (x : ℝ) (hx : 0 ≤ x) : weight (1/2) x = ↑(Real.sqrt x) := by
    rw [weight_nonneg _ hx,Real.sqrt_eq_rpow]
    split
    · subst x; simp
    · rfl
  have he : M = diagIn h.1.eigenvectorUnitary (fun p => ↑(h.1.eigenvalues p)) :=
    h.1.spectral_theorem
  rw [← he] at g
  simp only [Function.comp_def,hn _ (h.eigenvalues_nonneg _)] at g
  rw [sqrt_eq_diag h]
  exact g

theorem Frame.extend_inv (e : Frame E) (h : M.PosDef) (i j : A) :
    Reweight invMonoidWithZeroHom (fun n => (extendBy E M ^ (n+1)) i j)
      (extendBy E M⁻¹ i j) := by
  let d : U → ℂ := fun p => ↑(h.1.eigenvalues p)
  let u := h.1.eigenvectorUnitary
  have he : M = diagIn u d := h.1.spectral_theorem
  have hv : M⁻¹ = diagIn u (invMonoidWithZeroHom ∘ d) := by
    apply Matrix.inv_eq_right_inv
    rw [he,diagIn_mul]
    have hn (p : U) : d p ≠ 0 := by
      unfold d
      exact_mod_cast (h.eigenvalues_pos p).ne'
    have hm : (fun i => d i * (invMonoidWithZeroHom ∘ d) i) = (fun _ => 1) :=
      funext fun p => mul_inv_cancel₀ (hn p)
    rw [hm,diagIn,diagonal_one,map_one]
  rw [hv,he]
  exact e.extend_reweight _ _ _ i j

theorem SupportProjection.reweight (h : SupportProjection M N) (hm : M.IsHermitian) (i j : U) :
    Reweight (weight 0) (fun n => (M ^ (n+1)) i j) (N i j) := by
  let d : U → ℂ := fun p => ↑(hm.eigenvalues p)
  let u := hm.eigenvectorUnitary
  have he : M = diagIn u d := hm.spectral_theorem
  let f : U → ℂ := fun t => if d t = 0 then 0 else 1
  have hf : SupportProjection M (diagIn u f) := by
    refine ⟨(diagIn_psd _ _ ?_).isHermitian,?_,?_,diagIn u fun t => (d t)⁻¹,?_⟩
    · intro p; unfold f; split <;> simp
    · rw [diagIn_mul]
      congr 1; funext t; unfold f; split <;> simp
    · rw [he,diagIn_mul]
      congr 1; funext t; by_cases hz : d t = 0 <;> simp [f,hz]
    · rw [he,diagIn_mul]
      congr 1; funext t; by_cases hz : d t = 0 <;> simp [f,hz]
  have g : Frame (1 : Sq U) := frame_iff.mpr (by simp)
  have w := g.extend_reweight (weight 0) u d i j
  rw [h.unique hf,he]
  simpa [extendBy,Function.comp_def,weight,f] using w

end Holant

import Holant.Delta

/-!
# Detecting positive products after a power

The root operation uses a multiplicative reweighting on a positive
spectrum. Product form is closed under the resulting specialization.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {M : Sq A} {H G : Sq (A × B)} {m : ℕ}

theorem PowerPoint.root (h : M.PosSemidef) (hm : 0 < m) : PowerPoint (M^m) M := by
  let d (i : A) : ℂ := ↑(h.1.eigenvalues i)
  have he : M = diagIn h.1.eigenvectorUnitary d := h.1.spectral_theorem
  have hp := PowerPoint.diagIn_map (weight (m : ℝ)⁻¹) h.1.eigenvectorUnitary
    (fun i => d i ^ m)
  have hr : weight (m : ℝ)⁻¹ ∘ (fun i => d i ^ m) = d := by
    funext i
    simp only [Function.comp_apply,d,← Complex.ofReal_pow]
    have hn := h.eigenvalues_nonneg i
    rw [weight_nonneg _ (pow_nonneg hn _), Real.pow_rpow_inv_natCast hn hm.ne']
    split
    · next hz => rw [eq_zero_of_pow_eq_zero hz,Complex.ofReal_zero]
    · rfl
  rw [hr] at hp
  rw [he,diagIn_pow]
  exact hp

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem factors_closed {S : Set (Sq (A × B))} (h : G ∈ zClosure entries S)
    (hs : ∀ X ∈ S, Factors (A := A) (B := B) (R := ℂ) X) :
    Factors (A := A) (B := B) (R := ℂ) G := by
  apply (factors_iff_minorLaw _).mpr
  intro i l j t p r q u
  have hv (i j : A × B) : PolyFn entries (fun X : Sq (A × B) => X i j) :=
    PolyFn.var _ (i,j)
  exact ((hv (i,l) (j,t)).mul (hv (p,r) (q,u))).equal
    ((hv (i,r) (j,u)).mul (hv (p,l) (q,t))) h
    fun _ hx => (factors_iff_minorLaw _).mp (hs _ hx) i l j t p r q u

theorem Factors.power_point (h : Factors (A := A) (B := B) (R := ℂ) H)
    (hp : PowerPoint H G) : Factors (A := A) (B := B) (R := ℂ) G := by
  apply factors_closed hp
  rintro _ ⟨n,rfl⟩
  exact h.powers (n+1)

namespace Interaction

omit [DecidableEq A] [DecidableEq B] in
theorem hermitian (h : H.IsHermitian) : (defect H).IsHermitian := by
  have hl : (left H).IsHermitian := by
    ext i j
    simp [left,star_sum,h.apply]
  have hr : (right H).IsHermitian := by
    ext i j
    simp [right,star_sum,h.apply]
  have ht : star H.trace = H.trace := by rw [← trace_conjTranspose,h.eq]
  exact (h.smul ht).sub (by rw [Matrix.IsHermitian,conjTranspose_kronecker,hl.eq,hr.eq])

omit [DecidableEq A] [DecidableEq B] in
theorem pd [Nonempty A] [Nonempty B] (h : H.PosDef) (hd : delta H = 0) :
    Factors (A := A) (B := B) (R := ℂ) H := by
  have he : defect H = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by rw [(hermitian h.isHermitian).eq]; exact hd)
  have hn := h.trace_pos.ne'
  have hv := sub_eq_zero.mp he
  have hu : H = (H.trace⁻¹ • left H) ⊗ₖ right H := by
    rw [smul_kronecker,← hv,inv_smul_smul₀ hn]
  exact ⟨_,_,fun i s j t => congrArg (fun M => M (i,s) (j,t)) hu⟩

theorem test [Nonempty A] [Nonempty B] (h : H.PosDef) (hm : 0 < m) :
    delta (H^m) = 0 ↔ Factors (A := A) (B := B) (R := ℂ) H := by
  have hp := (h.posSemidef.pow m).posDef_iff_isUnit.mpr (h.isUnit.pow m)
  exact ⟨fun hd => (pd hp hd).power_point (.root h.posSemidef hm),fun hf => zero (hf.powers _)⟩

end Interaction
end Holant

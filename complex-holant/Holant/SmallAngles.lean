import Holant.AdjointSpan
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Small spectral angles simultaneously on a finite list

The principal self-adjoint argument is needed only in a neighborhood
of identity in each occupied type. A slot of negative sign contributes
the negative of its angle.
-/

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace Holant.Replica
open Classical

def phase (x : ℝ) : ℂ := Complex.exp (↑x * Complex.I)
theorem phase_add (x y) : phase (x + y) = phase x * phase y := by
  simp [phase,add_mul,Complex.exp_add]
theorem phase_neg (x) : phase (-x) = star (phase x) := by
  simp [phase,← Complex.exp_conj]

variable {A : Type}

section Spectral
variable [Fintype A] [DecidableEq A] [Nonempty A]

omit [Nonempty A] in
theorem exp_diag (H : selfAdjoint (Sq A))
    (h : H.val.IsHermitian) :
    (selfAdjoint.expUnitary H).val =
      diagIn h.eigenvectorUnitary (fun i => phase (h.eigenvalues i)) := by
  let U := h.eigenvectorUnitary
  let d : A → ℂ := fun i => ↑(h.eigenvalues i)
  have he : Complex.I • H.val =
      (Unitary.toUnits U).val * diagonal (Complex.I • d) * ((Unitary.toUnits U)⁻¹).val := by
    have hu : H.val = U.val * diagonal d * U.valᴴ := h.spectral_theorem
    rw [diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (Complex.I • ·) hu
  rw [selfAdjoint.expUnitary_coe,he,Matrix.exp_units_conj,Matrix.exp_diagonal]
  have hw : NormedSpace.exp (Complex.I • d) = fun i => phase (h.eigenvalues i) := by
    funext i
    rw [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,mul_comm,phase,Complex.exp_eq_exp_ℂ]
  rw [hw]
  rfl

omit [Nonempty A] in
theorem argHerm (u : unitary (Sq A)) : (Unitary.argSelfAdjoint u).val.IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (Unitary.argSelfAdjoint u).property

theorem unitary_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (1 : unitary (Sq A)), ‖u.val - 1‖ < 2 ∧
      ∀ i : A, |(argHerm u).eigenvalues i| < ε := by
  let r (u : unitary (Sq A)) := ‖u.val - 1‖
  have hc : Continuous r := (continuous_subtype_val.sub continuous_const).norm
  have hr : r 1 = 0 := by simp [r]
  have hv := Real.continuous_arccos.comp (show Continuous (fun u => 1 - r u ^ 2 / 2) by fun_prop)
  have hh : Real.arccos (1 - r 1 ^ 2 / 2) < ε := by simpa [hr]
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show r 1 < 2 by simp [hr])),
    hv.continuousAt.eventually (gt_mem_nhds hh)] with u h₁ h₂
  refine ⟨h₁,fun i => ?_⟩
  let h := isHermitian_iff_isSelfAdjoint.mpr (Unitary.argSelfAdjoint u).property
  have he := spectrum.norm_le_norm_of_mem (h.eigenvalues_mem_spectrum_real i)
  rw [Real.norm_eq_abs] at he
  apply he.trans_lt
  change ‖Unitary.argSelfAdjoint u‖ < ε
  rw [Unitary.norm_argSelfAdjoint h₁]
  exact h₂
end Spectral

abbrev Angles := ∀ s : Site, s.ι → ℝ

def angle (t : Angles) : {A : Type} → Bundle A → A → ℝ
  | _, .empty, _ => 0
  | _, @Bundle.atom I n true _ _, i => t ⟨I,n⟩ i
  | _, @Bundle.atom I n false _ _, i => -t ⟨I,n⟩ i
  | _, .pair a b, i => angle t a i.1 + angle t b i.2

def axis (g : GroupU) : GroupU :=
  fun s => (isHermitian_iff_isSelfAdjoint.mpr
    (Unitary.argSelfAdjoint (g s)).property).eigenvectorUnitary

def angles (g : GroupU) : Angles :=
  fun s => (isHermitian_iff_isSelfAdjoint.mpr
    (Unitary.argSelfAdjoint (g s)).property).eigenvalues

def rotation (t : Angles) : GroupU := fun s =>
  ⟨diagonal (fun i => phase (t s i)),by
    have he := diag_unitary (1 : unitary (Sq s.ι)) (fun i => phase (t s i))
      (fun i => Complex.norm_exp_ofReal_mul_I _)
    simpa [diagIn,Unitary.conjStarAlgAut_apply] using he⟩

def rebuilt (g : GroupU) : GroupU := axis g * rotation (angles g) * (axis g)⁻¹

theorem rebuild_site (s : Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : GroupU), rebuilt g s = g s ∧ ∀ i, |angles g s i| < ε := by
  have ht : Tendsto (fun g : GroupU => g s) (𝓝 1) (𝓝 1) :=
    (continuous_apply s).tendsto 1
  filter_upwards [ht.eventually (unitary_near hε)] with g h
  refine ⟨?_,h.2⟩
  apply Subtype.ext
  exact (exp_diag (Unitary.argSelfAdjoint (g s))
    (isHermitian_iff_isSelfAdjoint.mpr (Unitary.argSelfAdjoint (g s)).property)).symm.trans
      (congrArg Subtype.val (expUnitary_argSelfAdjoint h.1))

theorem rebuild_bundle (a : Bundle A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : GroupU), rho (rebuilt g) a = rho g a ∧
      ∀ i, |angle (angles g) a i| < ε := by
  induction a generalizing ε with
  | empty => exact Eventually.of_forall fun _ => ⟨rfl,fun _ => by simpa [angle]⟩
  | @atom I n s _ _ =>
    let t : Site := ⟨I,n⟩
    filter_upwards [rebuild_site t hε] with g h
    cases s
    · exact ⟨congrArg (fun M => M.val.map star) h.1,fun i => by
        rw [angle,abs_neg]
        exact h.2 _⟩
    · exact ⟨congrArg Subtype.val h.1,h.2⟩
  | pair a b ha hb =>
    filter_upwards [ha (half_pos hε),hb (half_pos hε)] with g h k
    refine ⟨by rw [rho,rho,h.1,k.1],fun i => ?_⟩
    rw [angle]
    exact (abs_add_le _ _).trans_lt (by linarith [h.2 i.1,k.2 i.2])

end Holant.Replica

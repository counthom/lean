import Holant.ResidualBoundaryReturn
import Holant.ResidualCoverTrace
import Holant.ResidualControl
import Holant.Scalars

/-!
# Integral transport over an algebraically closed coefficient subfield

Path comparison is reflection of proportionality under a field map.
Common spectral valuation descends by characteristic polynomials and
the restricted valuation ring. The lattice construction can therefore
be carried out entirely inside the original algebraically closed field.
-/

namespace Holant.Residual
open Matrix Classical Polynomial
noncomputable section

namespace Restrict
variable {K L S E D : Type} [Field K] [Field L] (φ : K →+* L)
  (O : ValuationSubring L)

theorem comparison {x y : K} (h : O.valuation (φ x) ≤ O.valuation (φ y)) :
    (O.comap φ).valuation x ≤ (O.comap φ).valuation y := by
  obtain ⟨c, hc⟩ := (O.valuation_le_iff _ _).mp h
  by_cases hy : y = 0
  · subst y
    rw [map_zero, mul_zero] at hc
    have he := φ.injective ((map_zero φ).trans hc)
    rw [← he]
  · have hh : x / y ∈ O.comap φ := by
      rw [ValuationSubring.mem_comap, map_div₀, ← hc,
        mul_div_cancel_right₀ _ (fun hz => hy (φ.injective (hz.trans (map_zero φ).symm)))]
      exact c.property
    exact ((O.comap φ).valuation_le_iff _ _).mpr ⟨⟨x/y, hh⟩, div_mul_cancel₀ _ hy⟩

variable [Fintype D] [DecidableEq D] {M N : Matrix D D K}

theorem spectral {x : K} (hx : x ∈ spectrum K M) : φ x ∈ spectrum L (φ.mapMatrix M) := by
  rw [mem_spectrum_iff_isRoot_charpoly] at hx ⊢
  rw [RingHom.mapMatrix_apply, Matrix.charpoly_map]
  exact hx.map

theorem uniform (h : UniformValue O (φ.mapMatrix M)) : UniformValue (O.comap φ) M := by
  intro x hx y hy
  have he := h _ (spectral φ hx) _ (spectral φ hy)
  exact le_antisymm (comparison φ O he.le) (comparison φ O he.ge)

theorem unit (h : IsUnit (φ.mapMatrix M)) : IsUnit M := by
  rw [isUnit_iff_isUnit_det, ← RingHom.map_det] at h
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact fun hz => h.ne_zero (by rw [hz, map_zero])

theorem scale (c : K) : φ.mapMatrix (c • M) = φ c • φ.mapMatrix M := by
  ext i j
  exact map_mul φ _ _

theorem inverse (h : IsUnit M) : φ.mapMatrix M⁻¹ = (φ.mapMatrix M)⁻¹ := by
  apply Eq.symm
  apply inv_eq_right_inv
  rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h), map_one]

theorem ray {c : L} (h : φ.mapMatrix N = c • φ.mapMatrix M) :
    ∃ b : K, N = b • M := by
  by_cases hm : M = 0
  · subst M
    rw [map_zero, smul_zero] at h
    refine ⟨0, ?_⟩
    rw [zero_smul]
    exact Matrix.ext fun i j => φ.injective
      ((congrArg (fun A => A i j) h).trans (map_zero φ).symm)
  obtain ⟨i,j,hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! h
    exact hm (Matrix.ext h)
  let b := N i j / M i j
  have hb : φ b = c := by
    have he : φ (N i j) = c * φ (M i j) := congrArg (fun A => A i j) h
    rw [show b = _ from rfl, map_div₀, he,
      mul_div_cancel_right₀ _ (fun h => hij (φ.injective (h.trans (map_zero φ).symm)))]
  refine ⟨b, Matrix.ext fun u v => φ.injective ?_⟩
  have he : φ (N u v) = c * φ (M u v) := congrArg (fun A => A u v) h
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, hb, he]

variable {src dst : E → S} {A : E → Matrix D D K} {B : E → Matrix D D L}

theorem mapped (h : ∀ e, φ.mapMatrix (A e) = B e) (es : List E) :
    φ.mapMatrix (motion A es) = motion B es := by
  induction es with
  | nil => rw [motion, motion, map_one]
  | cons e es ih => rw [motion, motion, map_mul, ih, h]

theorem coherent (h : ∀ e, φ.mapMatrix (A e) = B e) (hc : Coherent src dst B) :
    Coherent src dst A := by
  intro s t es fs hw hu hl
  obtain ⟨c, he⟩ := hc hw hu hl
  exact ray φ (c := c) (by rw [mapped φ h, mapped φ h, he])

theorem special (h : ∀ e, φ.mapMatrix (A e) = B e) (hs : SpecialReturn O src dst B) :
    SpecialReturn (O.comap φ) src dst A := by
  intro s
  obtain ⟨es, hw, hn, hu⟩ := hs s
  exact ⟨es, hw, hn, uniform φ O (by rw [mapped φ h]; exact hu)⟩

theorem unimodular (h : Unimodular (O.comap φ) M) : Unimodular O (φ.mapMatrix M) :=
  ⟨fun i j => ValuationSubring.mem_comap.mp (h.entry i j),
    by rw [← RingHom.map_det, h.det, map_one]⟩

end Restrict

open Restrict
variable {S E X D : Type} [Fintype D] [DecidableEq D] {k : Subfield ℂ}
  [IsAlgClosed k] {O : ValuationSubring ℂ}

theorem Coherent.integral_over [Nonempty D] {src dst : E → S} {M : E → Sq D}
    (h : Coherent src dst M) (hr : Recurrent src dst) (hu : ∀ e, IsUnit (M e))
    (hs : SpecialReturn O src dst M) (hk : ∀ e, Over k (M e)) :
    ∃ (B : S → Sq D) (c : E → ℂ), (∀ s, IsUnit (B s) ∧ Over k (B s)) ∧
      (∀ e, c e ≠ 0 ∧ c e ∈ k) ∧
      ∀ e, Unimodular O ((B (dst e))⁻¹ * (c e • M e) * B (src e)) := by
  let A (e : E) : Matrix D D k := Matrix.of fun i j => ⟨M e i j, hk e i j⟩
  have he (e) : k.subtype.mapMatrix (A e) = M e := rfl
  have ha (e) := Restrict.unit k.subtype (M := A e) (by rw [he]; exact hu e)
  obtain ⟨B, c, hb, hc, hv⟩ :=
    Coherent.integral_transport (coherent k.subtype he h) hr ha (special k.subtype O he hs)
  refine ⟨fun s => k.subtype.mapMatrix (B s), fun e => c e,
    fun s => ⟨(hb s).map _, fun i j => (B s i j).property⟩,
    fun e => ⟨fun he => hc e (Subtype.ext he), (c e).property⟩, fun e => ?_⟩
  have hh := unimodular k.subtype O (hv e)
  rw [map_mul, map_mul, Restrict.inverse _ (hb _), Restrict.scale, he] at hh
  exact hh

namespace Chain.System
variable {d : System S E X} (hd : d.Local) (ht : d.Tested) (hk : ∀ e, Over k (d.word e).matrix)
include hd ht hk

theorem over_at_size (hr : Recurrent d.src d.dst) (hs : d.Special O) (r : ℕ) (hn : 0 < r) :
    ∃ (B : S → Sq (Fin r)) (c : E → ℂ), (∀ s, IsUnit (B s) ∧ Over k (B s)) ∧
      (∀ e, c e ≠ 0 ∧ c e ∈ k) ∧
      ∀ e, Unimodular O ((B (d.dst e))⁻¹ * (c e • d.model r e) * B (d.src e)) := by
  have hne : Nonempty (Fin r) := ⟨⟨0, hn⟩⟩
  apply Coherent.integral_over (coherent_model hd ht r) hr
    (model_unit hd r) (special_model hd hs r)
  intro e
  rw [model]
  split
  · exact fun _ _ => hk _ _ _
  · exact .one

/-- All frame entries, all transition scalars and all resulting
integral matrices remain in the specified coefficient field. -/
theorem integral_over [Fintype S] [Fintype E] [DecidableEq S]
    (hb : d.Balanced) (hr : d.Boundaries O) :
    ∃ (B : ∀ s, Sq (d.D s)) (c : E → ℂ), (∀ s, IsUnit (B s) ∧ Over k (B s)) ∧
      (∀ e, c e ≠ 0 ∧ c e ∈ k) ∧ ∀ e,
      let Y := (B (d.dst e))⁻¹ * (c e • (d.word e).matrix) * B (d.src e)
      IntegralPair O Y ∧ Over k Y := by
  choose B c hB hc hv using over_at_size hd ht hk (recurrent hd hb) (hr.special hd)
  let U (s : S) := (B _ (d.positive s) s).submatrix (d.index (s := s) rfl).symm
    (d.index (s := s) rfl).symm
  let a (e : E) := c _ (d.positive (d.src e)) e
  have hu (s : S) : IsUnit (U s) ∧ Over k (U s) :=
    ⟨(isUnit_submatrix_equiv _ _).mpr (hB _ _ _).1, fun _ _ => (hB _ _ _).2 _ _⟩
  have ha (e : E) : a e ≠ 0 ∧ a e ∈ k := hc _ _ e
  have he (s : S) (r : ℕ) (h : d.dim s = r) :
      U s = (B r (h ▸ d.positive s) s).submatrix (d.index h).symm (d.index h).symm := by
    subst r; rfl
  refine ⟨U, a, hu, ha, fun e => ⟨?_, ?_⟩⟩
  · have ht' := same_dim hd e
    have h := hv _ (d.positive (d.src e)) e
    rw [model, dite_eq_left ⟨ht', rfl⟩] at h
    rw [he _ _ ht']
    exact Unimodular.pull _ _ h
  · have hi : Over k (U (d.dst e))⁻¹ := inverse_over_subfield (hu _).2 (hu _).1
    have hm : Over k (a e • (d.word e).matrix) := fun i j => k.mul_mem (ha e).2 (hk e i j)
    exact (hi.mul hm).mul (hu _).2

end Chain.System

omit [Fintype D] [DecidableEq D] [IsAlgClosed k] in
theorem IntegralPair.integral_matrix {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {M : Matrix A B ℂ} (h : IntegralPair O M)
    {r : ℕ} (e : Fin r ≃ A) (f : Fin r ≃ B) :
    ∃ U : Cover.GL O r, ∀ i j, (U.val i j : ℂ) = M (e i) (f j) := by
  obtain ⟨N, hl, hr, hm⟩ := h
  let T : Matrix (Fin r) (Fin r) O := Matrix.of fun i j => ⟨M (e i) (f j), (hm _ _).1⟩
  let V : Matrix (Fin r) (Fin r) O := Matrix.of fun i j => ⟨N (f i) (e j), (hm _ _).2⟩
  have ht : O.subtype.mapMatrix T = M.submatrix e f := rfl
  have hv : O.subtype.mapMatrix V = N.submatrix f e := rfl
  have hu {A : Matrix (Fin r) (Fin r) O} (h : O.subtype.mapMatrix A = 1) : A = 1 := by
    have he := h.trans (map_one O.subtype.mapMatrix).symm
    exact Matrix.ext fun i j => Subtype.ext (congrArg (fun M => M i j) he)
  refine ⟨⟨T, V, hu ?_, hu ?_⟩, fun _ _ => rfl⟩
  · rw [map_mul, ht, hv, submatrix_mul_equiv, hl, submatrix_one_equiv]
  · rw [map_mul, ht, hv, submatrix_mul_equiv, hr, submatrix_one_equiv]

end
end Holant.Residual

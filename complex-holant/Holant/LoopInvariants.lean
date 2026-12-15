import Holant.Interaction

/-! # Polynomial tests on separately transformed loops -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Interaction
open Classical

variable {A B I : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {D : Type} {c : D → I → ℂ}

omit [DecidableEq A] in
theorem poly_trace {F : D → Sq A} (h : ∀ i j, PolyFn c (fun d => F d i j)) :
    PolyFn c (fun d => (F d).trace) :=
  PolyFn.sum (v := fun d i => F d i i) fun i => h i i

omit [DecidableEq A] [DecidableEq B] in
theorem poly_defect {F : D → Sq (A × B)} (h : ∀ i j, PolyFn c (fun d => F d i j)) :
    Residual.PolynomialMap c entries (fun d => defect (F d)) := by
  rintro ⟨⟨i,s⟩,j,t⟩
  have hl : PolyFn c (fun d => left (F d) i j) :=
    PolyFn.sum (v := fun d l => F d (i,l) (j,l)) fun l => h _ _
  have hr : PolyFn c (fun d => right (F d) s t) :=
    PolyFn.sum (v := fun d l => F d (l,s) (l,t)) fun l => h _ _
  exact ((poly_trace h).mul (h (i,s) (j,t))).sub (hl.mul hr)

theorem poly_delta (m : ℕ) {F : D → Sq (A × B)}
    (h : Residual.PolynomialMap c entries F) :
    PolyFn c (fun d => delta ((F d)^m)) := by
  have he (m : ℕ) : Residual.PolynomialMap c entries (fun d => F d ^ m) := by
    induction m with
    | zero => simp only [pow_zero]; exact fun _ => PolyFn.const _ _
    | succ m ih => simp only [pow_succ]; exact Words.poly_mul ih h
  have hp := poly_defect (F := fun d => F d ^ m) (c := c) fun i j => he m (i,j)
  exact poly_trace (F := fun d => defect (F d ^ m) * defect (F d ^ m)) fun i j =>
    Words.poly_mul hp hp (i,j)

theorem poly_char (z t : ℂ) {F : D → Sq A} (h : Residual.PolynomialMap c entries F) :
    PolyFn c (fun d => (z • (1 : Sq A) - t • F d).det) := by
  apply PolyFn.det
  intro i j
  exact (PolyFn.const c ((z • (1 : Sq A)) i j)).sub ((PolyFn.const c t).mul (h (i,j)))

theorem char_sim {U R : Sq A} (hu : R*U = 1) (Y : Sq A) (z t : ℂ) :
    (z • (1 : Sq A) - t • (U*Y*R)).det = (z • (1 : Sq A) - t • Y).det := by
  have he : z • (1 : Sq A) - t • (U*Y*R) = U*(z • (1 : Sq A) - t • Y)*R := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.smul_mul,mul_eq_one_comm.mp hu]
  rw [he,det_mul,det_mul,mul_comm _ R.det,← mul_assoc,← det_mul,hu,det_one,one_mul]

def Similar (X Y : Sq (A × B)) : Prop :=
  ∃ (U R : Sq A) (V S : Sq B), R*U = 1 ∧ S*V = 1 ∧ Y = (U ⊗ₖ V)*X*(R ⊗ₖ S)

structure Same (X Y : Sq (A × B)) : Prop where
  spectrum : ∀ t : ℂ, _root_.spectrum ℂ (t • Y) = _root_.spectrum ℂ (t • X)
  delta : ∀ m : ℕ, Interaction.delta (Y^m) = Interaction.delta (X^m)

theorem closure_same {S : Set D} {x : D} {F : D → Sq (A × B)} {X : Sq (A × B)}
    (hp : Residual.PolynomialMap c entries F) (hx : x ∈ zClosure c S)
    (hs : ∀ y ∈ S, Similar X (F y)) : Same X (F x) := by
  constructor
  · intro t
    ext z
    have he : (z • (1 : Sq (A × B)) - t • F x).det = (z • (1 : Sq (A × B)) - t • X).det := by
      refine (poly_char z t hp).equal (.const _ _) hx ?_
      intro y hy
      obtain ⟨U,R,V,T,hu,hv,he⟩ := hs y hy
      rw [he]
      exact char_sim (by rw [← mul_kronecker_mul,hu,hv,one_kronecker_one]) _ _ _
    rw [spectrum.mem_iff,spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,
      isUnit_iff_isUnit_det,he,← isUnit_iff_isUnit_det]
  · intro m
    refine (poly_delta m hp).equal (.const _ _) hx ?_
    intro y hy
    obtain ⟨U,R,V,T,hu,hv,he⟩ := hs y hy
    rw [he,delta_pow_sim hu hv]

end Holant.Interaction

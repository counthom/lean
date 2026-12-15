import Holant.ResidualPairedNetwork
import Holant.ResidualAlgebraicTransport

/-!
# Basis changes on an entire paired network

The permutation of the local pairs determines which internal indices
are shared. The operator on all the indices intertwines with the tensor
product of the local basis changes, so the complete sum is invariant.
-/

namespace Holant.Residual
open Matrix Classical Equiv
noncomputable section

namespace Gauge

variable {D : Type} [Fintype D] {I J R : D → Type}
  [∀ u, Fintype (I u)] [∀ u, Fintype (J u)] [∀ u, Fintype (R u)] (σ : Perm D)

abbrev Steps (I : D → Type) := ∀ u, Matrix (I (σ u)) (I u) ℂ

def contract (M : Steps σ I) :=
  ∑ x : ∀ u, I u, ∏ u, M u (x (σ u)) (x u)

def action (M : Steps σ I) : Sq (∀ u, I u) :=
  Matrix.of fun y x => ∏ u, M u (y (σ u)) (x u)

def frame (B : ∀ u, Matrix (I u) (J u) ℂ) : Matrix (∀ u, I u) (∀ u, J u) ℂ :=
  Matrix.of fun y x => ∏ u, B u (y u) (x u)

omit [∀ u, Fintype (I u)] [∀ u, Fintype (R u)] in
theorem frame_mul (B : ∀ u, Matrix (I u) (J u) ℂ) (C : ∀ u, Matrix (J u) (R u) ℂ) :
    frame B * frame C = frame (fun u => B u * C u) := by
  ext y x
  simp only [frame, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun u z => B u (y u) z * C u z (x u))).symm

omit [∀ u, Fintype (I u)] in
theorem frame_one [∀ u, DecidableEq (I u)] : frame (fun u => (1 : Sq (I u))) = 1 := by
  ext y x
  rw [frame, Matrix.of_apply]
  by_cases h : y = x
  · subst y; simp
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem contract_scale (M : Steps σ I) (c : D → ℂ) :
    contract σ (fun u => c u • M u) = (∏ u, c u) * contract σ M := by
  simp only [contract, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.mul_sum]

omit [∀ u, Fintype (J u)] in
theorem after (M : Steps σ I) (B : ∀ u, Matrix (I u) (J u) ℂ) (y : ∀ u, I u) (x : ∀ u, J u) :
    (action σ M * frame B) y x = ∏ u, (M u * B u) (y (σ u)) (x u) := by
  simp only [action, frame, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun u z => M u (y (σ u)) z * B u z (x u))).symm

omit [∀ u, Fintype (I u)] in
theorem before (N : Steps σ J) (B : ∀ u, Matrix (I u) (J u) ℂ) (y : ∀ u, I u) (x : ∀ u, J u) :
    (frame B * action σ N) y x = ∏ u, (B (σ u) * N u) (y (σ u)) (x u) := by
  have he (z : ∀ u, J u) : ∏ u, B u (y u) (z u) = ∏ u, B (σ u) (y (σ u)) (z (σ u)) :=
    (Equiv.prod_comp σ (fun u => B u (y u) (z u))).symm
  simp only [frame, action, Matrix.mul_apply, Matrix.of_apply, he, ← Finset.prod_mul_distrib]
  rw [← (piCongrLeft J σ).sum_comp]
  simp only [piCongrLeft_apply_apply]
  exact (Fintype.prod_sum (fun u z => B (σ u) (y (σ u)) z * N u z (x u))).symm

theorem rebase [∀ u, DecidableEq (I u)] [∀ u, DecidableEq (J u)]
    (M : Steps σ I) (N : Steps σ J) (B : ∀ u, Matrix (I u) (J u) ℂ)
    (C : ∀ u, Matrix (J u) (I u) ℂ)
    (hl : ∀ u, B u * C u = 1) (hr : ∀ u, C u * B u = 1)
    (h : ∀ u, B (σ u) * N u = M u * B u) :
    contract σ N = contract σ M := by
  have he : frame B * action σ N = action σ M * frame B := by
    ext y x
    rw [before, after]
    exact Finset.prod_congr rfl fun u _ => by rw [h]
  have hb : frame B * frame C = 1 := by rw [frame_mul, funext hl, frame_one]
  have hc : frame C * frame B = 1 := by rw [frame_mul, funext hr, frame_one]
  change (action σ N).trace = (action σ M).trace
  rw [← Matrix.one_mul (action σ N), ← hc, Matrix.mul_assoc, he,
    trace_mul_comm, Matrix.mul_assoc, hb, Matrix.mul_one]

end Gauge

namespace Chain.System

variable {S E X : Type} (d : System S E X) {O : ValuationSubring ℂ}

/-- State bases and scalars for a transition catalogue. -/
structure AlgebraicFrames (O : ValuationSubring ℂ) where
  B : ∀ s, Sq (d.D s)
  c : E → ℂ
  unit : ∀ s, IsUnit (B s)
  over : ∀ s, Over algNumbers (B s)
  scalar : ∀ e, c e ≠ 0 ∧ c e ∈ algNumbers
  integral : ∀ e,
    let Y := (B (d.dst e))⁻¹ * (c e • (d.word e).matrix) * B (d.src e)
    IntegralPair O Y ∧ Over algNumbers Y

theorem frames [Fintype S] [Fintype E] [DecidableEq S]
    (hd : d.Local) (ht : d.Tested) (hk : ∀ e, Over algNumbers (d.word e).matrix)
    (hb : d.Balanced) (hr : d.Boundaries O) : Nonempty (d.AlgebraicFrames O) := by
  obtain ⟨B, c, hu, hc, hv⟩ := integral_over hd ht hk hb hr
  exact ⟨B, c, fun s => (hu s).1, fun s => (hu s).2, hc, hv⟩

/-- The output index of a transition is the input index of its successor. -/
def along (e : E) (s : S) (h : d.dst e = s) : Matrix (d.D s) (d.D (d.src e)) ℂ :=
  h ▸ (d.word e).matrix

theorem index_cast {s : S} {r : ℕ} (h : d.dim s = r) (i : Fin (d.dim s)) :
    d.index h (Fin.cast h i) = d.index (s := s) rfl i := by
  subst r
  rfl

namespace AlgebraicFrames
variable {d} (F : d.AlgebraicFrames O)

def forward (s : S) := (F.B s).submatrix id (d.index (s := s) rfl)
def backward (s : S) := (F.B s)⁻¹.submatrix (d.index (s := s) rfl) id

theorem forward_back (s : S) : F.forward s * F.backward s = 1 := by
  rw [forward, backward, submatrix_mul_equiv,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (F.unit s)), submatrix_id_id]

theorem back_forward (s : S) : F.backward s * F.forward s = 1 := by
  rw [backward, forward, ← submatrix_mul _ _ _ id _ Function.bijective_id, nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp (F.unit s)), submatrix_one_equiv]

def changed (e : E) :=
  (F.B (d.dst e))⁻¹ * (F.c e • (d.word e).matrix) * F.B (d.src e)

theorem choose_matrices (hd : d.Local) :
    ∃ U : ∀ e, Cover.GL O (d.dim (d.src e)), ∀ e i j,
      ((U e).val i j : ℂ) = F.changed e (d.index (same_dim hd e) i) (d.index rfl j) := by
  choose U hu using fun e => (F.integral e).1.integral_matrix
    (d.index (same_dim hd e)) (d.index rfl)
  exact ⟨U, hu⟩

theorem intertwines (hd : d.Local) (e : E) (s : S) (h : d.dst e = s)
    (a : d.dim s = d.dim (d.src e)) :
    F.forward s * Matrix.of (fun i j => F.changed e
      (d.index (same_dim hd e) (Fin.cast a i)) (d.index rfl j)) =
      (F.c e • d.along e s h) * F.forward (d.src e) := by
  subst s
  have he : Matrix.of (fun i j => F.changed e
      (d.index (same_dim hd e) (Fin.cast a i)) (d.index rfl j)) =
      (F.changed e).submatrix (d.index (s := d.dst e) rfl) (d.index (s := d.src e) rfl) := by
    ext i j
    rw [Matrix.of_apply, submatrix_apply, index_cast]
  rw [he, forward, forward, submatrix_mul_equiv, changed, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (F.unit _)), Matrix.one_mul]
  exact submatrix_mul (F.c e • (d.word e).matrix) _ id id _ Function.bijective_id

end AlgebraicFrames
end Chain.System
end
end Holant.Residual

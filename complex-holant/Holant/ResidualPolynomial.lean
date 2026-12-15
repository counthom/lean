import Holant.ResidualCharpoly

/-!
# Polynomial forms of the residual identities

The defects make sense over any commutative ring and commute with change of coefficients.
Over a field, when the dimension is nonzero in the field, their vanishing is equivalent
to the identities in Lemma 13.4. This supports both Zariski closure and reduction.
-/

namespace Holant.Residual
open Matrix Polynomial

variable {V R S : Type*} [Fintype V] [DecidableEq V] [CommRing R] [CommRing S]

/-- Cleared trace identity. -/
def traceDefect (M N : Matrix V V R) : R :=
  (M * N).trace * Fintype.card V - M.trace * N.trace

/-- Cayley–Hamilton with denominators cleared. -/
def powerDefect (M : Matrix V V R) : Matrix V V R :=
  ((Fintype.card V : R) • M - M.trace • (1 : Matrix V V R)) ^ Fintype.card V

omit [DecidableEq V] in
theorem traceDefect_smul (c d : R) (M N : Matrix V V R) :
    traceDefect (c • M) (d • N) = c * d * traceDefect M N := by
  simp only [traceDefect, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

theorem powerDefect_smul (c : R) (M : Matrix V V R) :
    powerDefect (c • M) = c ^ Fintype.card V • powerDefect M := by
  unfold powerDefect
  rw [trace_smul, smul_eq_mul, ← smul_smul, smul_comm (Fintype.card V : R) c,
    ← smul_sub, smul_pow]

theorem mapMatrix_smul (f : R →+* S) (c : R) (M : Matrix V V R) :
    f.mapMatrix (c • M) = f c • f.mapMatrix M := by
  ext i j
  exact f.map_mul c (M i j)

theorem mapMatrix_trace (f : R →+* S) (M : Matrix V V R) :
    f M.trace = (f.mapMatrix M).trace := AddMonoidHom.map_trace f M

theorem map_traceDefect (f : R →+* S) (M N : Matrix V V R) :
    f (traceDefect M N) = traceDefect (f.mapMatrix M) (f.mapMatrix N) := by
  unfold traceDefect
  rw [map_sub, map_mul, map_mul, map_natCast, mapMatrix_trace, mapMatrix_trace, mapMatrix_trace,
    map_mul]

theorem map_powerDefect (f : R →+* S) (M : Matrix V V R) :
    f.mapMatrix (powerDefect M) = powerDefect (f.mapMatrix M) := by
  unfold powerDefect
  rw [map_pow, map_sub, mapMatrix_smul, mapMatrix_smul, map_natCast, mapMatrix_trace, map_one]

variable {K : Type*} [Field K]

omit [DecidableEq V] in
theorem traceDefect_eq_zero_iff (hd : (Fintype.card V : K) ≠ 0) (M N : Matrix V V K) :
    traceDefect M N = 0 ↔ (M * N).trace = M.trace * N.trace / Fintype.card V := by
  rw [eq_div_iff hd, traceDefect, sub_eq_zero]

theorem powerDefect_eq_zero_iff (hd : (Fintype.card V : K) ≠ 0) (M : Matrix V V K) :
    powerDefect M = 0 ↔ M.charpoly = (X - C (M.trace / Fintype.card V)) ^ Fintype.card V := by
  let c := M.trace / Fintype.card V
  have he : powerDefect M = (Fintype.card V : K) ^ Fintype.card V •
      (M - c • (1 : Matrix V V K)) ^ Fintype.card V := by
    unfold c powerDefect
    rw [← smul_pow, smul_sub, smul_smul, mul_div_cancel₀ _ hd]
  rw [he, smul_eq_zero, or_iff_right (pow_ne_zero _ hd)]
  constructor
  · intro hn
    exact charpoly_of_center_nilpotent ⟨_, hn⟩
  · intro hc
    have hn := M.aeval_self_charpoly
    rw [hc, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hn
    exact hn

end Holant.Residual

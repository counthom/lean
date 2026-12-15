import Holant.ResidualPowers

/-!
# Stable image and support projections

A projection onto the stable image of a possibly singular matrix lies in the
Zariski closure of its positive powers. For a Hermitian matrix the projection is
orthogonal and its range is already the range of the first power.
-/

namespace Holant.Residual
open Matrix
open scoped Algebra ComplexOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A commuting projector agreeing with the identity on the stable image and
with zero on the stable kernel. -/
structure StableProjector (A E : Matrix V V ℂ) : Prop where
  idem : IsIdempotentElem E
  comm : Commute E A
  stable : ∃ n : ℕ, ∀ m ≥ n, E * A ^ m = A ^ m ∧
    ∃ B, E = A ^ m * B ∧ E = B * A ^ m

theorem StableProjector.range_ker {A E : Matrix V V ℂ} (h : StableProjector A E) :
    ∃ n : ℕ, ∀ m ≥ n, E.mulVecLin.range = (A ^ m).mulVecLin.range ∧
      E.mulVecLin.ker = (A ^ m).mulVecLin.ker := by
  obtain ⟨n, hn⟩ := h.stable
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨he, B, hb, hb'⟩ := hn m hm
  have he' : A ^ m * E = A ^ m := (h.comm.pow_right m).eq.symm.trans he
  constructor
  · apply le_antisymm
    · rw [hb, mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · have hle := LinearMap.range_comp_le_range (A ^ m).mulVecLin E.mulVecLin
      rwa [← mulVecLin_mul, he] at hle
  · apply le_antisymm
    · have hle := LinearMap.ker_le_ker_comp E.mulVecLin (A ^ m).mulVecLin
      rwa [← mulVecLin_mul, he'] at hle
    · rw [hb', mulVecLin_mul]
      exact LinearMap.ker_le_ker_comp _ _

/-- The Noetherian argument is applied to left translations by powers of Y. -/
theorem stable_of_multiple {A Y : Matrix V V ℂ} (hc : Commute A Y)
    (hi : IsIdempotentElem (A * Y)) {n : ℕ} (hn : A * Y * A ^ n = A ^ n) :
    StableProjector A (A * Y) ∧
      A * Y ∈ zClosure matrixEntries (Set.range fun m : ℕ => A ^ (m + 1)) := by
  have hm (m : ℕ) (h : n ≤ m) : A * Y * A ^ m = A ^ m := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Matrix.mul_assoc, hn]
  have hid (l : ℕ) : Y ^ (l + 1) * A ^ (l + 1) = A * Y := by
    rw [← hc.symm.mul_pow, hc.symm.eq, hi.pow_succ_eq]
  constructor
  · refine ⟨hi, (Commute.refl A).mul_left hc.symm, n + 1, fun m h => ⟨hm m
      ((Nat.le_succ _).trans h), Y ^ m, ?_, ?_⟩⟩
    · rw [← hc.mul_pow, hi.pow_eq (by omega)]
    · rw [← hc.symm.mul_pow, hc.symm.eq, hi.pow_eq (by omega)]
  · apply zClosure_of_translates matrixEntries (fun l => A ^ (l + 1))
      (fun l Z => Y ^ (l + 1) * Z) (fun l => matrix_left_polynomial _) _ hid
    intro l
    refine ⟨l + (n + 1), fun m h => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨n + t, ?_⟩
    change A ^ (n + t + 1) = Y ^ (l + 1) * A ^ (l + (n + 1) + t + 1)
    rw [show l + (n + 1) + t + 1 = l + 1 + (n + t + 1) by omega,
      pow_add A (l + 1), ← Matrix.mul_assoc, hid, hm _ (by omega)]

/-- The factor and the projector can be chosen over the original coefficient field. -/
theorem exists_commuting_factor {K : Type*} [Field K] (A : Matrix V V K) :
    ∃ (Y : Matrix V V K) (n : ℕ), Commute A Y ∧ IsIdempotentElem (A * Y) ∧
      A * Y * A ^ n = A ^ n := by
  let x : K[A] := ⟨A, Algebra.self_mem_adjoin_singleton K A⟩
  obtain ⟨y, n, he, hn⟩ := exists_idempotent_multiple K x
  have he' : IsIdempotentElem (A * y.val) := he.map (K[A]).val
  have hn' := congrArg (K[A]).val hn
  rw [map_mul, map_pow, map_mul] at hn'
  exact ⟨y.val, n, Algebra.commute_of_mem_adjoin_self y.property, he', hn'⟩

/-- No spectral decomposition, positivity or invertibility is assumed. -/
theorem exists_stable_projector (A : Matrix V V ℂ) :
    ∃ E, StableProjector A E ∧
      E ∈ zClosure matrixEntries (Set.range fun m : ℕ => A ^ (m + 1)) := by
  obtain ⟨Y, _, hc, hi, hn⟩ := exists_commuting_factor A
  exact ⟨A * Y, stable_of_multiple hc hi hn⟩

theorem exists_stable_projector_over {K : Subfield ℂ} {A : Matrix V V ℂ}
    (ha : ∀ i j, A i j ∈ K) :
    ∃ E, StableProjector A E ∧
      E ∈ zClosure matrixEntries (Set.range fun m : ℕ => A ^ (m + 1)) ∧
      ∀ i j, E i j ∈ K := by
  let B : Matrix V V K := Matrix.of fun i j => ⟨A i j, ha i j⟩
  let f : Matrix V V K →+* Matrix V V ℂ := K.subtype.mapMatrix
  have hb : f B = A := rfl
  obtain ⟨Y, n, hc, hi, hn⟩ := exists_commuting_factor B
  have hc' := hc.map f
  have hi' := hi.map f
  have hn' := congrArg f hn
  rw [map_mul, map_pow, map_mul, hb] at hn'
  rw [map_mul, hb] at hi'
  rw [hb] at hc'
  obtain ⟨hs, hz⟩ := stable_of_multiple hc' hi' hn'
  refine ⟨A * f Y, hs, hz, ?_⟩
  rw [← hb, ← map_mul]
  exact fun i j => ((B * Y) i j).property

theorem StableProjector.hermitian {A E : Matrix V V ℂ} (h : StableProjector A E)
    (ha : A.IsHermitian) : E.IsHermitian := by
  obtain ⟨n, hn⟩ := h.stable
  obtain ⟨he, B, hb, _⟩ := hn n le_rfl
  have he' : A ^ n * E = A ^ n := (h.comm.pow_right n).eq.symm.trans he
  have hh := congrArg Matrix.conjTranspose he'
  rw [conjTranspose_mul, (ha.pow _).eq] at hh
  have hq : Eᴴ * E = E := by
    calc
      Eᴴ * E = Eᴴ * (A ^ n * B) := congrArg (Eᴴ * ·) hb
      _ = E := by rw [← Matrix.mul_assoc, hh, ← hb]
  have hq' := congrArg Matrix.conjTranspose hq
  rw [conjTranspose_mul, conjTranspose_conjTranspose, hq] at hq'
  exact hq'.symm

theorem hermitian_nilpotent_eq_zero {A : Matrix V V ℂ} (ha : A.IsHermitian)
    (hn : IsNilpotent A) : A = 0 := by
  have aux (n : ℕ) (h : A ^ (2 ^ n) = 0) : A = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      apply ih
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [(ha.pow _).eq, ← pow_two, ← pow_mul, ← pow_succ]
      exact h
  obtain ⟨n, hn⟩ := hn
  exact aux n (pow_eq_zero_of_le Nat.lt_two_pow_self.le hn)

theorem StableProjector.fixes {A E : Matrix V V ℂ} (h : StableProjector A E)
    (ha : A.IsHermitian) : E * A = A := by
  have hc : Commute (1 - E) A := (Commute.one_left A).sub_left h.comm
  have hh : ((1 - E) * A).IsHermitian := by
    change ((1 - E) * A)ᴴ = _
    rw [conjTranspose_mul, ha.eq, (isHermitian_one.sub (h.hermitian ha)).eq, hc.eq]
  obtain ⟨n, hn⟩ := h.stable
  have hi : IsIdempotentElem (1 - E) := by
    unfold IsIdempotentElem
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h.idem.eq,
      sub_self, sub_zero]
  have hz : (1 - E) * A = 0 := by
    apply hermitian_nilpotent_eq_zero hh
    refine ⟨n + 1, ?_⟩
    rw [hc.mul_pow, hi.pow_succ_eq, Matrix.sub_mul, Matrix.one_mul, (hn _ (Nat.le_succ n)).1,
      sub_self]
  rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at hz

/-- The orthogonal support projection of a Hermitian matrix is a positive-power
limit in the Zariski sense, including the zero matrix. -/
theorem exists_orthogonal_support {A : Matrix V V ℂ} (ha : A.IsHermitian) :
    ∃ E : Matrix V V ℂ, E.IsHermitian ∧ IsIdempotentElem E ∧
      E.mulVecLin.range = A.mulVecLin.range ∧ E * A = A ∧
      E ∈ zClosure matrixEntries (Set.range fun m : ℕ => A ^ (m + 1)) := by
  obtain ⟨E, h, hz⟩ := exists_stable_projector A
  refine ⟨E, h.hermitian ha, h.idem, ?_, h.fixes ha, hz⟩
  apply le_antisymm
  · obtain ⟨n, hn⟩ := h.range_ker
    rw [(hn _ (Nat.le_succ n)).1, pow_succ', mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · have hle := LinearMap.range_comp_le_range A.mulVecLin E.mulVecLin
    rwa [← mulVecLin_mul, h.fixes ha] at hle

end Holant.Residual

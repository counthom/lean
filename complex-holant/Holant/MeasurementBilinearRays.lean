import Holant.MeasurementBilinearLines

/-!
# Projectively commuting lines already form the full group

A nonscalar projective centralizer of a spanning family must have zero
trace. The orthogonality bound then shows that the original lines
exhaust the group. No unitarity or finite-order assumption is needed.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {T I : Type} [Fintype T] [DecidableEq T] [Nonempty T] (U : I → RayMatrix T)

def rayCentralizer : Subgroup (RayMatrix T) :=
  (Subgroup.centralizer (Set.range fun i => ray (U i))).comap ray

omit [Nonempty T] in
theorem mem_rayCentralizer {V : RayMatrix T} :
    V ∈ rayCentralizer U ↔ ∀ i, Commute (ray (U i)) (ray V) := by
  rw [rayCentralizer, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
  exact ⟨fun h i => h _ ⟨i, rfl⟩, by rintro h _ ⟨i, rfl⟩; exact h i⟩

omit [Nonempty T] in
theorem commute_of_trace_ne {A V : RayMatrix T} (h : Commute (ray A) (ray V))
    (ht : V.val.trace ≠ 0) : V.val * A.val = A.val * V.val := by
  have hh : ray (A * V * A⁻¹) = ray V := by
    rw [map_mul, map_mul, map_inv, h.eq, mul_inv_cancel_right]
  obtain ⟨z, hz⟩ := ray_eq.mp hh
  have he := congrArg (fun X => X.val.trace) hz
  rw [Units.val_mul, Units.val_mul, trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul, scale_val_mul, trace_smul, smul_eq_mul] at he
  have h1 : (z : ℂ) = 1 := mul_right_cancel₀ ht (by rw [one_mul]; exact he.symm)
  have he' := congrArg Units.val hz
  rw [Units.val_mul, Units.val_mul, scale_val_mul, h1, one_smul] at he'
  rw [← he', Matrix.mul_assoc _ (A⁻¹).val A.val, Units.inv_mul, Matrix.mul_one, he']

theorem centralizer_trace_zero (hs : Submodule.span ℂ (Set.range fun i => (U i).val) = ⊤)
    (V : RayMatrix T) (hv : V ∈ rayCentralizer U) (hn : ray V ≠ 1) :
    V.val.trace = 0 := by
  by_contra ht
  have hall (Y : Sq T) (hy : Y ∈ Submodule.span ℂ (Set.range fun i => (U i).val)) :
      V.val * Y = Y * V.val := by
    induction hy using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨i, rfl⟩ := he
      exact commute_of_trace_ne ((mem_rayCentralizer U).mp hv i) ht
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]
    | add X Y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
    | smul c X _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]
  obtain ⟨c, hc⟩ := scalar_of_commute_all (fun Y => hall Y (hs.symm ▸ Submodule.mem_top))
  exact hn (scalar_ray (fun he => V.ne_zero (hc.trans (by rw [he, zero_smul]))) hc)

theorem projectively_commuting_system
    (hs : Submodule.span ℂ (Set.range fun i => (U i).val) = ⊤)
    (hc : ∀ i j, Commute (ray (U i)) (ray (U j))) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (R : RaySystem G T),
      (∀ g h : G, g * h = h * g) ∧
      Set.range (fun i => gateOf (U i)) = Set.range (fun g => gateOf (R.U g)) := by
  have hm (i : I) : U i ∈ rayCentralizer U := (mem_rayCentralizer U).mpr (fun j => hc j i)
  obtain ⟨inst, P, hp, hall⟩ := projected_system (centralizer_trace_zero U hs) hm hs
  refine ⟨(rayCentralizer U).map ray, inferInstance, inst, P, ?_, ?_⟩
  · intro g h
    obtain ⟨i, hi⟩ := hall g
    obtain ⟨j, hj⟩ := hall h
    apply Subtype.ext
    change g.val * h.val = h.val * g.val
    rw [← hi, ← hj]
    exact hc i j
  · ext X
    constructor
    · rintro ⟨i, rfl⟩
      let g : (rayCentralizer U).map ray := ⟨ray (U i), U i, hm i, rfl⟩
      exact ⟨g, paired_ray (show ray (P.U g) = ray (U i) from (hp g).1)⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨i, hi⟩ := hall g
      exact ⟨i, paired_ray (hi.trans (hp g).1.symm)⟩

variable [Fintype I]

theorem central_lines_system {M : I → Super T T} (hp : ∀ i, M i * M i = M i)
    (hr : ∀ i, (M i).rank = 1) (hs : ∑ i, M i = 1)
    (hl : ∀ i, ∃ c : ℂ, act (shuffle (M i)) 1 = c • 1)
    (hc : ∀ i j, shuffle (M i) * M j = M j * shuffle (M i)) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (R : RaySystem G T),
      (∀ g h : G, g * h = h * g) ∧
      Set.range (scaledPairs M) = Set.range (fun g => gateOf (R.U g)) := by
  choose V hv using fun i => line_of_rank_one (hp i) (hr i) (hl i)
  have he : scaledPairs M = (fun i => gateOf (V i)) := funext hv
  rw [he]
  exact projectively_commuting_system V (lines_span hv hs)
    (fun i j => (hv i).commute (hv j) (hc i j))

end
end Holant.Measurement

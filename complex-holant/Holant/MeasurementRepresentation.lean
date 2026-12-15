import Holant.MeasurementTensor

/-!
# The uniformly oriented representation

Take one projective matrix ray at each row of the lifted code. The resulting
product of tensor powers is an ordinary representation of the direct power
of the group. Its character is the regular character, by the identity minor.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

section Ordered
variable {J M : Type*} [Monoid M]

theorem ordered_mul (f g : J → M) (hc : ∀ i j, Commute (g i) (f j)) (l : List J) :
    (l.map fun i => f i * g i).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hh : Commute (g i) (l.map f).prod := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact hc i j
    simp only [List.map_cons, List.prod_cons, ih, hh.mul_mul_mul_comm]

theorem ordered_one (l : List J) : (l.map fun _ => (1 : M)).prod = 1 := by
  induction l with
  | nil => rfl
  | cons _ l ih => rw [List.map_cons, List.prod_cons, ih, one_mul]

theorem ordered_single [DecidableEq J] (j : J) (f : J → M)
    (l : List J) (h : l.Nodup) :
    (l.map fun i => if i = j then f i else 1).prod = if j ∈ l then f j else 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.prod_cons, ih hl]
    by_cases he : i = j
    · subst i; simp [hi]
    · simp [he, Ne.symm he]

end Ordered

variable {J G D : Type*} [Fintype D] [DecidableEq D]

theorem ordered_tensor_prod {I : Type*} [Fintype I] [DecidableEq I]
    (l : List J) (A : J → I → Matrix D D ℂ) :
    (l.map fun j => tensor (A j)).prod = tensor (fun i => (l.map fun j => A j i).prod) := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, tensor_one]
  | cons _ l ih => simp only [List.map_cons, List.prod_cons, ih, tensor_mul]

namespace RaySystem
variable [Fintype J] [DecidableEq J] [CommGroup G] [Fintype G] {N : ℕ}
  (P : RaySystem G D) {v : J → J ⊕ J → ℤ}

/-- The product order can be fixed independently of the group letters. -/
def action (v : J → J ⊕ J → ℤ) (t : J → G) : Matrix (J ⊕ J → D) (J ⊕ J → D) ℂ :=
  (Finset.univ.toList.map fun j => powered (v j) (P.U (t j))).prod

theorem action_one (v : J → J ⊕ J → ℤ) : P.action v 1 = 1 := by
  simp only [action, Pi.one_apply, P.one, powered_one, ordered_one]

theorem action_trace_zero (hv : IntegerRows (2 * N) v) {t : J → G} (ht : t ≠ 1) :
    (P.action v t).trace = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ht
  let A (i : J) (l : J ⊕ J) := (P.U (t i) ^ (v i l)).val
  have he (i : J) :
      A i (Sum.inl j) = if i = j then (P.U (t i)).val else 1 := by
    unfold A
    rw [hv.left]
    by_cases hi : i = j <;> simp [hi]
  unfold action
  change (List.prod (Finset.univ.toList.map fun i => tensor (A i))).trace = _
  rw [ordered_tensor_prod, tensor_trace]
  apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl j))
  simp only [he]
  rw [ordered_single j (fun i => (P.U (t i)).val) _ Finset.univ.nodup_toList,
    ite_eq_left_iff.mpr (by simp)]
  exact P.trace_zero _ hj

theorem action_trace_one (v : J → J ⊕ J → ℤ) :
    (P.action v 1).trace = (Fintype.card (J → G) : ℂ) := by
  rw [P.action_one, Matrix.trace_one, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_sum, P.size, ← pow_mul, two_mul]

variable [Nonempty D]

theorem row_mul (hn : Fintype.card G ∣ N) (hv : IntegerRows (2 * N) v)
    (i : J) (g h : G) :
    powered (v i) (P.U g) * powered (v i) (P.U h) = powered (v i) (P.U (g * h)) := by
  rw [powered_twist_mul (P.twist g h) (phase_of_dvd (P.root hn g h) (hv.pairs_divisible i)),
    P.mul, powered_scale (hv.total i)]

theorem row_commute (hn : Fintype.card G ∣ N) (hv : IntegerRows (2 * N) v)
    (i j : J) (g h : G) :
    Commute (powered (v i) (P.U g)) (powered (v j) (P.U h)) :=
  powered_commute (P.twist g h) (phase_of_dvd (P.root hn g h) (hv.dot_divisible i j))

theorem action_mul (hn : Fintype.card G ∣ N) (hv : IntegerRows (2 * N) v)
    (t s : J → G) : P.action v (t * s) = P.action v t * P.action v s := by
  unfold action
  simp only [Pi.mul_apply, ← P.row_mul hn hv]
  exact ordered_mul _ _ (fun i j => P.row_commute hn hv i j (s i) (t j)) _

/-- An honest representation, recorded as a homomorphism of matrix monoids. -/
def representation (hn : Fintype.card G ∣ N) (hv : IntegerRows (2 * N) v) :
    (J → G) →* Matrix (J ⊕ J → D) (J ⊕ J → D) ℂ where
  toFun := P.action v
  map_one' := P.action_one v
  map_mul' := P.action_mul hn hv

end RaySystem
end
end Holant.Measurement

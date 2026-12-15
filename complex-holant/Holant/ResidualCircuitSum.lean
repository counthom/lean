import Holant.ResidualScaleCovers
import Mathlib.Algebra.BigOperators.Fin

/-!
# A circuit as a sum over all its internal wire indices

The successor of the last index is the first index. A circuit of
length one is allowed. No trace identities for the entries are assumed.
-/

namespace Holant.Residual.Cover
open Classical Matrix Finset
noncomputable section

namespace Index

variable {R : Type} {n : ℕ}

def next (hn : 0 < n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, hn⟩

def input (x : Fin n → R) (y : R) :=
  if h : 0 < n then x ⟨0, h⟩ else y

def out (x : Fin n → R) (y : R) (i : Fin n) :=
  if h : i.val + 1 < n then x ⟨i.val + 1, h⟩ else y

def append (x : Fin n → R) (y : R) := Fin.snoc (α := fun _ => R) x y

theorem input_append (x : Fin n → R) (u y : R) :
    input (append x u) y = input x u := by
  by_cases hn : 0 < n
  · rw [input, dite_eq_left (Nat.succ_pos _), input, dite_eq_left hn]
    exact Fin.snoc_castSucc (α := fun _ => R) u x ⟨0, hn⟩
  · have he := Nat.eq_zero_of_not_pos hn
    subst n
    rw [input, dite_eq_left (Nat.succ_pos _), input, dite_eq_right hn]
    exact Fin.snoc_last (α := fun _ => R) u x

theorem out_append (x : Fin n → R) (u y : R) (i : Fin n) :
    out (append x u) y i.castSucc = out x u i := by
  have hh : i.castSucc.val + 1 < n + 1 := Nat.succ_lt_succ i.isLt
  rw [out, dite_eq_left hh, out]
  by_cases h : i.val + 1 < n
  · rw [dite_eq_left h]
    exact Fin.snoc_castSucc (α := fun _ => R) u x ⟨_, h⟩
  · rw [dite_eq_right h]
    have he : (⟨i.castSucc.val + 1, hh⟩ : Fin (n+1)) = Fin.last n := by
      apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_last]; omega
    rw [he, append, Fin.snoc_last]

theorem close (hn : 0 < n) (x : Fin n → R) (i : Fin n) :
    out x (x ⟨0, hn⟩) i = x (next hn i) := by
  unfold out next
  split <;> rfl

variable {O D : Type} [CommRing O] {r : ℕ} (M : D → Cover.GL O r) (f : ℕ → D)

def weight (x : Fin n → Fin r) (y : Fin r) :=
  ∏ i : Fin n, (M (f i.val)).val (out x y i) (x i)

theorem weight_append (x : Fin n → Fin r) (u y : Fin r) :
    weight M f (append x u) y = weight M f x u * (M (f n)).val y u := by
  rw [weight, Fin.prod_univ_castSucc, weight]
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro i _
    rw [out_append, append, Fin.snoc_castSucc, Fin.val_castSucc]
  · rw [out, Fin.val_last, dite_eq_right (lt_irrefl _), append, Fin.snoc_last]

theorem expand (n : ℕ) (y : Fin r) (h : Fin r → O) :
    ∑ i, (read M (segment f n)).val y i * h i =
      ∑ x : Fin n → Fin r, weight M f x y * h (input x y) := by
  induction n generalizing y with
  | zero =>
    simp [read, segment, Matrix.one_apply, ite_mul, weight, input]
  | succ n ih =>
    rw [segment_next, read_append, read_single, Units.val_mul]
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum, ih, Finset.mul_sum]
    rw [← (Fin.snocEquiv (n := n) (fun _ => Fin r)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
    change _ = weight M f (append x u) y * h (input (append x u) y)
    rw [weight_append, input_append, mul_assoc, mul_left_comm]

theorem trace_expansion (hn : 0 < n) :
    (read M (segment f n)).val.trace =
      ∑ x : Fin n → Fin r, ∏ i : Fin n, (M (f i.val)).val (x (next hn i)) (x i) := by
  have he (y) : (read M (segment f n)).val y y =
      ∑ x : Fin n → Fin r, if x ⟨0, hn⟩ = y then weight M f x y else 0 := by
    simpa [input, hn, mul_ite] using expand M f n y (fun i => if i = y then 1 else 0)
  rw [Matrix.trace]
  simp only [diag_apply, he]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_ite_eq, ite_eq_left (mem_univ _), weight]
  exact prod_congr rfl fun i _ => by rw [close hn]

end Index
end
end Holant.Residual.Cover

import Holant.ResidualMultiply

/-!
# Products of matrix units indexed by a finite set of slots

Each slot may use a different matrix algebra. Products are taken in an
arbitrary fixed order. Only operators from different slots commute.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {A J : Type} {D : J → Type} [Fintype A] [DecidableEq A]
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

/-- Unital orthogonal matrix factors whose distinct images commute. -/
structure CommutingFactors (T : ∀ j, TraceEmbedding (D j) A) : Prop where
  unital : ∀ j, (T j).repr 1 = 1
  adjoint : ∀ j X, ((T j).repr X)ᴴ = (T j).repr Xᴴ
  commute : ∀ i j, i ≠ j → ∀ X Y, (T i).repr X * (T j).repr Y = (T j).repr Y * (T i).repr X

def ordered (T : ∀ j, TraceEmbedding (D j) A) (s : List J) (x y : ∀ j, D j) : Sq A :=
  (s.map fun i => factorUnits (T i) (x i) (y i)).prod

variable {T : ∀ j, TraceEmbedding (D j) A}

theorem ordered_nil (T : ∀ j, TraceEmbedding (D j) A) (x y : ∀ j, D j) : ordered T [] x y = 1 := rfl

theorem ordered_cons (T : ∀ j, TraceEmbedding (D j) A) (i : J) (s : List J) (x y : ∀ j, D j) :
    ordered T (i :: s) x y = factorUnits (T i) (x i) (y i) * ordered T s x y := by
  simp [ordered]

theorem ordered_congr {s : List J} {x y u v : ∀ j, D j}
    (hx : ∀ i ∈ s, x i = u i) (hy : ∀ i ∈ s, y i = v i) : ordered T s x y = ordered T s u v := by
  unfold ordered
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [hx i hi, hy i hi]

namespace CommutingFactors
variable (h : CommutingFactors T)
include h

theorem units (i : J) : FactorUnits (factorUnits (T i)) :=
  factorUnits_spec (T i) (h.unital i)

theorem commute_unit (i j : J) (hij : i ≠ j) (a b : D i) (c d : D j) :
    factorUnits (T i) a b * factorUnits (T j) c d =
      factorUnits (T j) c d * factorUnits (T i) a b := h.commute i j hij _ _

theorem commute_word {i : J} {s : List J} (hi : i ∉ s) (a b : D i) (x y : ∀ j, D j) :
    factorUnits (T i) a b * ordered T s x y = ordered T s x y * factorUnits (T i) a b := by
  induction s with
  | nil => rw [ordered_nil, Matrix.mul_one, Matrix.one_mul]
  | cons j s ih =>
    simp only [List.mem_cons, not_or] at hi
    obtain ⟨hne, hn⟩ := hi
    rw [ordered_cons, ← Matrix.mul_assoc, h.commute_unit i j hne,
      Matrix.mul_assoc, ih hn, ← Matrix.mul_assoc]

theorem adjoint_word {s : List J} (hs : s.Nodup) (x y : ∀ j, D j) :
    (ordered T s x y)ᴴ = ordered T s y x := by
  induction s with
  | nil => rw [ordered_nil, ordered_nil, conjTranspose_one]
  | cons i s ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hs
    have he : (factorUnits (T i) (x i) (y i))ᴴ = factorUnits (T i) (y i) (x i) := by
      rw [factorUnits, h.adjoint, conjTranspose_single, star_one, factorUnits]
    rw [ordered_cons, ordered_cons, conjTranspose_mul, he, ih hn, h.commute_word hi]

theorem word_pair {s : List J} {i : J} (hi : i ∉ s) (x y u v : ∀ j, D j) :
    ordered T (i :: s) x y * ordered T (i :: s) u v =
      (factorUnits (T i) (x i) (y i) * factorUnits (T i) (u i) (v i)) *
        (ordered T s x y * ordered T s u v) := by
  rw [ordered_cons, ordered_cons, Matrix.mul_assoc, ← Matrix.mul_assoc (ordered T s x y),
    ← h.commute_word hi]
  simp only [Matrix.mul_assoc]

theorem word_mul {s : List J} (hs : s.Nodup) (x y z : ∀ j, D j) :
    ordered T s x y * ordered T s y z = ordered T s x z := by
  induction s with
  | nil => simp [ordered_nil]
  | cons i s ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hs
    rw [h.word_pair hi, (h.units i).mul, ih hn, ordered_cons]

theorem word_off {s : List J} (hs : s.Nodup) (x y u v : ∀ j, D j)
    (hd : ∃ i ∈ s, y i ≠ u i) : ordered T s x y * ordered T s u v = 0 := by
  induction s with
  | nil => simp at hd
  | cons i s ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hs
    rw [h.word_pair hi]
    obtain ⟨j, hj, hne⟩ := hd
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [(h.units j).off _ _ _ _ hne, Matrix.zero_mul]
    · rw [ih hn ⟨j, hj, hne⟩, Matrix.mul_zero]

variable [DecidableEq J]

theorem act_word {s : List J} (hs : s.Nodup) {i : J} (hi : i ∈ s)
    (a b : D i) (x y : ∀ j, D j) :
    factorUnits (T i) a b * ordered T s x y =
      if b = x i then ordered T s (Function.update x i a) y else 0 := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hs
    rw [ordered_cons, ordered_cons]
    rcases List.mem_cons.mp hi with rfl | htail
    · rw [← Matrix.mul_assoc, Function.update_self]
      have he : ordered T s (Function.update x i a) y = ordered T s x y :=
        ordered_congr (fun k hk => Function.update_of_ne (by rintro rfl; exact hj hk) _ _) (fun _ _ => rfl)
      rw [he]
      split
      · next h0 => rw [h0, (h.units i).mul]
      · next h0 => rw [(h.units i).off _ _ _ _ h0, Matrix.zero_mul]
    · have hne : i ≠ j := by rintro rfl; exact hj htail
      rw [← Matrix.mul_assoc, h.commute_unit i j hne, Matrix.mul_assoc, ih hn htail,
        Function.update_of_ne hne.symm]
      split <;> simp

variable [Nonempty A] [∀ j, Nonempty (D j)]

theorem word_seed {s : List J} (hs : s.Nodup) : ∃ x, ordered T s x x ≠ 0 := by
  induction s with
  | nil => exact ⟨fun _ => Classical.arbitrary _, one_ne_zero⟩
  | cons i s ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hs
    obtain ⟨x, hx⟩ := ih hn
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show (∑ a, factorUnits (T i) a a * ordered T s x x) ≠ 0 by
        rw [← Matrix.sum_mul, (h.units i).total, Matrix.one_mul]
        exact hx)
    have hsame (j) (hj : j ∈ s) : Function.update x i a j = x j :=
      Function.update_of_ne (by rintro rfl; exact hi hj) _ _
    refine ⟨Function.update x i a, ?_⟩
    rw [ordered_cons, Function.update_self, ordered_congr hsame hsame]
    exact ha

end CommutingFactors
end
end Holant.Residual

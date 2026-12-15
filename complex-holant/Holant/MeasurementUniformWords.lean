import Holant.MeasurementSectorRows

/-!
# Products in disjoint corners

Any nonzero product of supported letters lies in a single sector. This
fact removes inconsistent tuples when sector and word labels are still
independent physical wires.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {W B J : Type} {D G : B → Type}

def sameSector (b : B) (t : J → G b) (i : J) : Σ b, G b := ⟨b, t i⟩

theorem sameSector_injective (b : B) : Function.Injective (sameSector (J := J) (G := G) b) := by
  intro u v he
  funext i
  exact eq_of_heq (Sigma.mk.inj (congrFun he i)).2

theorem sameSector_exists (t : J → Σ b, G b) (b : B) (h : ∀ i, (t i).1 = b) :
    ∃ (s : J → G b), sameSector b s = t := by
  have he (i : J) : ∃ z : G b, (⟨b, z⟩ : Σ b, G b) = t i := by
    have hh := h i
    rcases ht : t i with ⟨c, x⟩
    rw [ht] at hh
    change c = b at hh
    subst c
    exact ⟨x, rfl⟩
  choose s hs using he
  exact ⟨s, funext hs⟩

variable [Fintype W] [DecidableEq W]

theorem ordered_scalar (l : List J) (c : J → ℂ) (M : J → Sq W) :
    (l.map fun i => c i • M i).prod = (l.map c).prod • (l.map M).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

namespace Corners
variable [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)] (S : Corners W D)

theorem ordered_into (b : B) (T : J → Sq (D b)) (l : List J) (hne : l ≠ []) :
    (l.map fun i => S.into b (T i)).prod = S.into b (l.map T).prod := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons j l ih =>
    by_cases hz : l = []
    · simp [hz]
    · rw [List.map_cons, List.prod_cons, ih hz, S.into_mul, List.map_cons, List.prod_cons]

theorem compatible (b : J → B) (T : J → Sq W)
    (ht : ∀ i, ∃ M, T i = S.into (b i) M)
    (l : List J) (hne : l ≠ []) (hn : (l.map T).prod ≠ 0) :
    ∃ (c : B) (M : Sq (D c)), (∀ i ∈ l, b i = c) ∧ (l.map T).prod = S.into c M := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons j l ih =>
    obtain ⟨X, hx⟩ := ht j
    rw [List.map_cons, List.prod_cons] at hn ⊢
    by_cases hz : l = []
    · subst l
      exact ⟨b j, X, by simp, by simp [hx]⟩
    have hh : (l.map T).prod ≠ 0 := fun h => hn (by rw [h, Matrix.mul_zero])
    obtain ⟨c, Y, hy, he⟩ := ih hz hh
    have hc : b j = c := by
      by_contra h
      exact hn (by rw [hx, he, S.into_other h])
    subst c
    exact ⟨b j, X * Y, by simpa using hy, by rw [hx, he, S.into_mul]⟩

end Corners
end
end Holant.Measurement

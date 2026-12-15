import Holant.MeasurementSiteOperations

/-!
# Exposing the balanced rows

The systematic form of the code allows a fixed wiring pattern. For row i,
join the i-th slot on the left separately to each slot on the right, with
the required signed number of paired gates. The total exponent at the
chosen left slot is then exactly one.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {I J D A B : Type} {k : Subfield ℂ} {Γ : Menu}
variable {t : Bundle I} {a : Bundle A} {b : Bundle D}

def doubles (e : A ≃ (J → D)) : A × A ≃ (J ⊕ J → D) :=
  (e.prodCongr e).trans (Equiv.sumArrowEquivProdArrow J J D).symm

variable [Fintype J] [DecidableEq J] [DecidableEq D]

theorem single_site_entry (e : A ≃ (J → D)) (i : J)
    [DecidableEq B] (f : A ≃ D × B)
    (hf : ∀ x, (f x).1 = e x i)
    (he : ∀ x y, (f x).2 = (f y).2 ↔ ∀ j, j ≠ i → e x j = e y j)
    (M : Sq D) (x y : A) :
    (∏ j, (if i = j then M else (1 : Sq D)) (e x j) (e y j)) =
      M (f x).1 (f y).1 * (1 : Sq B) (f x).2 (f y).2 := by
  by_cases hu : (f x).2 = (f y).2
  · rw [Finset.prod_eq_single i, ite_eq_left rfl, hf, hf, hu, Matrix.one_apply_eq, mul_one]
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj), (he x y).mp hu j hj, Matrix.one_apply_eq]
    · simp
  · rw [Matrix.one_apply_ne hu, mul_zero]
    rw [he] at hu
    push Not at hu
    obtain ⟨j, hj, hz⟩ := hu
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [ite_eq_right (Ne.symm hj), Matrix.one_apply_ne hz])

def step (i j : J) (n : ℤ) : J ⊕ J → ℤ :=
  Sum.elim (fun l => if i = l then n else 0) (fun l => if j = l then -n else 0)

variable [Fintype D]

def onDoubles (e : A ≃ (J → D)) (v : J ⊕ J → ℤ) (U : RayMatrix D) : Sq (A × A) :=
  (powered v U).submatrix (doubles e) (doubles e)

def axis (e : A ≃ (J → D)) (i j : J) (M N : Sq D) : Sq (A × A) :=
  (tensor (Sum.elim (fun l => if i = l then M else 1) (fun l => if j = l then N else 1))).submatrix
    (doubles e) (doubles e)

omit [Fintype D] in
theorem axis_entry {C : Type} [DecidableEq B] [DecidableEq C]
    (e : A ≃ (J → D)) (i j : J) (f : A ≃ D × B) (g : A ≃ D × C)
    (hf : ∀ x, (f x).1 = e x i)
    (he : ∀ x y, (f x).2 = (f y).2 ↔ ∀ j, j ≠ i → e x j = e y j)
    (hg : ∀ x, (g x).1 = e x j)
    (hp : ∀ x y, (g x).2 = (g y).2 ↔ ∀ l, l ≠ j → e x l = e y l)
    (M N : Sq D) (x y : A × A) :
    axis e i j M N x y =
      (M ⊗ₖ N) ((f x.1).1, (g x.2).1) ((f y.1).1, (g y.2).1) *
        (1 : Sq (B × C)) ((f x.1).2, (g x.2).2) ((f y.1).2, (g y.2).2) := by
  simp only [axis, tensor, submatrix_apply, of_apply, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  change (∏ l, (if i = l then M else 1) (e x.1 l) (e y.1 l)) *
    (∏ l, (if j = l then N else 1) (e x.2 l) (e y.2 l)) = _
  rw [single_site_entry e i f hf he, single_site_entry e j g hg hp, kroneckerMap_apply]
  have ho : (1 : Sq (B × C)) = (1 : Sq B) ⊗ₖ (1 : Sq C) := one_kronecker_one.symm
  rw [ho, kroneckerMap_apply]
  exact mul_mul_mul_comm _ _ _ _

variable [Fintype I] [DecidableEq I] {U : I → RayMatrix D} {e : A ≃ (J → D)}

omit [Fintype D] in
theorem Sites.expose_axis {M N : I → Sq D} (h : Sites b a e)
    (hf : Exposed k Γ t (b ⊙ₕ b) (fun x => M x ⊗ₖ N x))
    (hc : Copies k Γ t) (ht : Has k Γ b 1) (i j : J) :
    Exposed k Γ t (a ⊙ₕ a) (fun x => axis e i j (M x) (N x)) := by
  classical
  obtain ⟨B, u, f, hu, pu, h₁, h₂⟩ := h.split i
  obtain ⟨C, w, g, hw, pw, h₃, h₄⟩ := h.split j
  have hi : Has k Γ (u ⊙ₕ w) (1 : Sq (B × C)) := (hu.pair hw).identity ht
  have hp := (pu.prod pw).trans (paired_permutation b u b w)
  have he := (hf.tensor (Exposed.fixed hc hi) hc).on_slots hp
  apply Draw.without_change he
  rintro ⟨l, x, y⟩
  exact (axis_entry e i j f g h₁ h₂ h₃ h₄ (M l) (N l) x y).symm

theorem Sites.balance_step (h : Sites b a e)
    (hf : Exposed k Γ t (b ⊙ₕ b) (fun x => gateOf (U x)))
    (hc : Copies k Γ t) (ht : Has k Γ b 1) (i j : J) (n : ℤ) :
    Exposed k Γ t (a ⊙ₕ a) (fun x => onDoubles e (step i j n) (U x)) := by
  have he (x : I) : onDoubles e (step i j n) (U x) =
      axis e i j (U x ^ n).val ((U x ^ n)⁻¹).val := by
    unfold onDoubles powered axis
    congr 2
    funext l
    cases l with
    | inl l => by_cases hl : i = l <;> simp [step, hl]
    | inr l => by_cases hl : j = l <;> simp [step, hl, _root_.zpow_neg]
  simp_rw [he]
  exact h.expose_axis (hf.paired_zpow hc ht n) hc ht i j

variable [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem onDoubles_add (v w : J ⊕ J → ℤ) (X : RayMatrix D) :
    onDoubles e (v + w) X = onDoubles e v X * onDoubles e w X := by
  simp only [onDoubles, submatrix_mul_equiv, powered, tensor_mul, Pi.add_apply,
    _root_.zpow_add, Units.val_mul]

omit [DecidableEq D] [Fintype D] [Fintype A] [DecidableEq A] in
theorem IntegerRows.balance_sum {v : J → J ⊕ J → ℤ} {q : ℕ} (hv : IntegerRows q v) (i : J) :
    (∑ j, step i j (-v i (Sum.inr j))) = v i := by
  have hu := hv.total i
  rw [Fintype.sum_sum_type] at hu
  simp only [hv.left, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hu
  funext l
  cases l with
  | inl l =>
    by_cases hl : i = l
    · subst l; simp [step, hv.left]; omega
    · simp [step, hl, hv.left]
  | inr l => simp [step]

theorem Sites.balance (h : Sites b a e)
    (hf : Exposed k Γ t (b ⊙ₕ b) (fun x => gateOf (U x)))
    (hc : Copies k Γ t) (ht : Has k Γ b 1) {v : J → J ⊕ J → ℤ} {q : ℕ}
    (hv : IntegerRows q v) (i : J) :
    Exposed k Γ t (a ⊙ₕ a) (fun x => onDoubles e (v i) (U x)) := by
  let w (j : J) := step i j (-v i (Sum.inr j))
  have he : ∑ j, w j = v i := hv.balance_sum i
  rw [← he]
  suffices hh : ∀ s : Finset J,
      Exposed k Γ t (a ⊙ₕ a) (fun x => onDoubles e (∑ j ∈ s, w j) (U x)) from hh _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, onDoubles, powered, Pi.zero_apply, zpow_zero, Units.val_one,
      tensor_one, submatrix_one_equiv]
    exact .fixed hc ((h.repeated.pair h.repeated).identity ht)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, onDoubles_add]
    exact (h.balance_step hf hc ht i j _).mul ih hc

end
end Holant.Measurement

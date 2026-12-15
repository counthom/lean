import Holant.MeasurementSectorGates
import Holant.MeasurementOriented

/-!
# Simultaneously oriented code rows

Place a supported identity on each pair of corresponding positions. These
commuting factors project onto a whole sector power. Inside this support,
the same signed two-slot operations as in the one-sector proof implement
every row of the integer code.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {W B J A : Type} {D G : B → Type}
  [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]

theorem ordered_axes (e : A ≃ (J → W)) (Z : Sq W) :
    (Finset.univ.toList.map fun j => axis e j j Z Z).prod =
      (tensor fun _ => Z).submatrix (doubles e) (doubles e) := by
  let T (j : J) : J ⊕ J → Sq W :=
    Sum.elim (fun l => if j = l then Z else 1) (fun l => if j = l then Z else 1)
  have he := ordered_weighted Finset.univ.toList (doubles e) (fun _ : J => 1) (fun j => tensor (T j))
  simp only [Units.val_one, one_smul, ordered_one] at he
  rw [ordered_tensor_prod] at he
  have hh (l : J ⊕ J) : (Finset.univ.toList.map (fun j => T j l)).prod = Z := by
    have hu (i : J) : (Finset.univ.toList.map (fun j => if j = i then Z else 1)).prod = Z := by
      rw [ordered_single i (fun _ => Z) _ Finset.univ.nodup_toList, ite_eq_left_iff.mpr (by simp)]
    cases l with
    | inl i => exact hu i
    | inr i => exact hu i
  simp_rw [hh] at he
  exact he

namespace Corners
variable [Nonempty J] [∀ b, DecidableEq (D b)] [∀ b, Fintype (D b)]
  [∀ b, Group (G b)] [∀ b, Fintype (G b)] (S : Corners W D)
  (P : ∀ b, RaySystem (G b) (D b))

def embeddedPower (e : A ≃ (J → W)) (v : J ⊕ J → ℤ) (x : Σ b, G b) : Sq (A × A) :=
  (S.replicas (doubles e)).into x.1 (powered v ((P x.1).U x.2))

omit [DecidableEq W] [DecidableEq A] in
theorem embedded_entry (e : A ≃ (J → W)) (v : J ⊕ J → ℤ) (x : Σ b, G b) :
    S.embeddedPower P e v x =
      (tensor fun l => S.signed P (v l) x).submatrix (doubles e) (doubles e) := by
  rw [embeddedPower, powered, S.replicas_into]
  rfl

omit [DecidableEq A] in
theorem embedded_step (e : A ≃ (J → W)) (v : J ⊕ J → ℤ) (i j : J) (n : ℤ)
    (x : Σ b, G b) :
    S.embeddedPower P e v x * axis e i j (S.signed P n x) (S.signed P (-n) x) =
      S.embeddedPower P e (v + step i j n) x := by
  rw [S.embedded_entry, S.embedded_entry, axis, submatrix_mul_equiv, tensor_mul]
  congr 2
  funext l
  cases l with
  | inl l =>
    by_cases hl : i = l
    · simp [step, hl, S.signed_add]
    · simp [step, hl]
  | inr l =>
    by_cases hl : j = l
    · simp [step, hl, S.signed_add]
    · simp [step, hl]

variable [Fintype B] [DecidableEq (Σ b, G b)]
  {k : Subfield ℂ} {Γ : Menu} {t : Bundle (Σ b, G b)} {w : Bundle W}
  {a : Bundle A} {e : A ≃ (J → W)}

theorem embedded_zero (h : Exposed k Γ t (w ⊙ₕ w) (S.paired P)) (hc : Copies k Γ t)
    (hi : Has k Γ w 1) (hs : Sites w a e) :
    Exposed k Γ t (a ⊙ₕ a) (S.embeddedPower P e 0) := by
  let F (i : J) (x : Σ b, G b) := axis e i i (S.into x.1 1) (S.into x.1 1)
  have he := S.powerPair_exposed P h hc 0
  rw [funext (S.powerPair_zero P)] at he
  have hf (i : J) : Exposed k Γ t (a ⊙ₕ a) (F i) := hs.expose_axis he hc hi i i
  have hh := Exposed.ordered F hc ((hs.repeated.pair hs.repeated).identity hi) hf Finset.univ.toList
  have hz (x : Σ b, G b) : (Finset.univ.toList.map fun j => F j x).prod =
      S.embeddedPower P e 0 x := by
    rw [S.embedded_entry]
    simp only [Pi.zero_apply, signed, zpow_zero, Units.val_one]
    exact ordered_axes _ _
  rw [funext hz] at hh
  exact hh

theorem embedded_row (h : Exposed k Γ t (w ⊙ₕ w) (S.paired P)) (hc : Copies k Γ t)
    (hi : Has k Γ w 1) (hs : Sites w a e) {q : ℕ} {v : J → J ⊕ J → ℤ}
    (hv : IntegerRows q v) (i : J) :
    Exposed k Γ t (a ⊙ₕ a) (S.embeddedPower P e (v i)) := by
  let n (j : J) := -v i (Sum.inr j)
  rw [← hv.balance_sum i]
  suffices hh : ∀ s : Finset J,
      Exposed k Γ t (a ⊙ₕ a) (S.embeddedPower P e (∑ j ∈ s, step i j (n j))) from hh _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact S.embedded_zero P h hc hi hs
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, add_comm, ← funext (S.embedded_step P e _ i j (n j))]
    exact ih.mul (hs.expose_axis (S.powerPair_exposed P h hc (n j)) hc hi i j) hc

variable [∀ b, Nonempty (D b)]

theorem full_identity (h : Exposed k Γ t (w ⊙ₕ w) (S.paired P)) (hc : Copies k Γ t)
    (hd : Draw k Γ t (reciprocal D)) (ht : ∑ b, S.into b 1 = 1) : Has k Γ w 1 := by
  have hp := S.projector_exposed P h hc hd
  have hu := (((hp.weight hc hd).weight hc hd).sum hc)
  rw [sector_average P (fun b => S.into b 1), ht] at hu
  exact hu

end Corners
end
end Holant.Measurement

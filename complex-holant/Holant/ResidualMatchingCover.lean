import Holant.ResidualScaling
import Mathlib.Data.Fintype.EquivFin

/-!
# Balanced multiplicities are exactly word assignments on finite covers

Copies of a vertex are tagged by its local words and numbered separately
within each word. The two incidences of a loop remain distinct. A vertex
not used by the assignment has empty fibre, as does its whole component.
-/

namespace Holant.Residual.Scaling
open Finset Classical Equiv
noncomputable section

variable {V E H I A B : Type}

theorem matching [Fintype A] [Fintype B] (f : A → H) (g : B → H)
    (h : ∀ j, Fintype.card {x // f x = j} = Fintype.card {y // g y = j}) :
    ∃ σ : A ≃ B, ∀ x, g (σ x) = f x := by
  let e (j) := Fintype.equivOfCardEq (h j)
  refine ⟨(sigmaFiberEquiv f).symm.trans ((sigmaCongrRight e).trans (sigmaFiberEquiv g)),
    fun x => ?_⟩
  exact (e (f x) ⟨x, rfl⟩).property

theorem matching_card [Fintype A] [Fintype B] {f : A → H} {g : B → H}
    (σ : A ≃ B) (h : ∀ x, g (σ x) = f x) (j : H) :
    Fintype.card {x // f x = j} = Fintype.card {y // g y = j} := by
  apply Fintype.card_congr
  exact σ.subtypeEquiv fun x => by rw [h]

structure Words (I V E H : Type) where
  vertex : I → V
  endpoint : Bool → E → V
  sector : ∀ (i : I) (p : Bool) (e : E), vertex i = endpoint p e → H

namespace Words

variable (d : Words I V E H) (n : I → ℕ)

def Occurs (i : I) (p : Bool) (e : E) (h : H) :=
  ∃ he : d.vertex i = d.endpoint p e, d.sector i p e he = h

def count (i : I) (p : Bool) (e : E) (h : H) : ℤ :=
  if d.Occurs i p e h then 1 else 0

def incidence (i : I) (q : E × H) : ℤ := d.count i true q.1 q.2 - d.count i false q.1 q.2

abbrev Copies (v : V) := {x : Σ i, Fin (n i) // d.vertex x.1 = v}

def tag (p : Bool) (e : E) (x : d.Copies n (d.endpoint p e)) :=
  d.sector x.val.1 p e x.property

def fiber (p : Bool) (e : E) (h : H) :
    {x // d.tag n p e x = h} ≃ {x : Σ i, Fin (n i) // d.Occurs x.1 p e h} where
  toFun x := ⟨x.1.val, x.1.property, x.2⟩
  invFun x := ⟨⟨x.val, x.property.choose⟩, x.property.choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl

structure Lift where
  wire : ∀ e, d.Copies n (d.endpoint true e) ≃ d.Copies n (d.endpoint false e)
  preserves : ∀ e x, d.tag n false e (wire e x) = d.tag n true e x

variable [Fintype I]

theorem card (p : Bool) (e : E) (h : H) :
    (Fintype.card {x // d.tag n p e x = h} : ℤ) = ∑ i, (n i : ℤ) * d.count i p e h := by
  rw [Fintype.card_congr (d.fiber n p e h), Fintype.card_subtype, card_filter,
    Fintype.sum_sigma, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : d.Occurs i p e h <;> simp [count, hi]

theorem balanced_iff : Balanced d.incidence n ↔ Nonempty (d.Lift n) := by
  have he (e) (h) : (∑ i, (n i : ℤ) * d.incidence i (e,h)) = 0 ↔
      Fintype.card {x // d.tag n true e x = h} = Fintype.card {x // d.tag n false e x = h} := by
    simp only [incidence, mul_sub, sum_sub_distrib, sub_eq_zero, ← d.card n, Nat.cast_inj]
  constructor
  · intro hn
    choose σ hσ using fun e => matching (d.tag n true e) (d.tag n false e)
      (fun h => (he e h).mp (hn (e, h)))
    exact ⟨σ, hσ⟩
  · rintro ⟨L⟩ ⟨e, h⟩
    exact (he e h).mpr (matching_card _ (L.preserves e) h)

variable {d n}

theorem Lift.sheets (L : d.Lift n) (e : E) :
    Fintype.card (d.Copies n (d.endpoint true e)) =
      Fintype.card (d.Copies n (d.endpoint false e)) :=
  Fintype.card_congr (L.wire e)

theorem live_iff (i : I) :
    Live d.incidence i ↔ ∃ n, Nonempty (d.Lift n) ∧ 0 < n i := by
  simp only [Live, balanced_iff]

theorem all_live (d : Words I V E H) :
    ∃ n, Nonempty (d.Lift n) ∧ ∀ i, 0 < n i ↔ Live d.incidence i := by
  obtain ⟨n, hn, hp⟩ := simultaneous d.incidence
  exact ⟨n, (d.balanced_iff n).mp hn, hp⟩

theorem scale_on_covers [Fintype E] [Fintype H] (d : Words I V E H) (v : I → ℚ)
    (hc : ∀ n, d.Lift n → 0 ≤ ∑ i, (n i : ℚ) * v i) :
    ∃ z : E × H → ℚ, ∀ i, 0 ≤ v i + ∑ q, (d.incidence i q : ℚ) * z q := by
  apply scale
  intro n hn
  obtain ⟨L⟩ := (d.balanced_iff n).mp hn
  exact hc n L

end Words
end
end Holant.Residual.Scaling

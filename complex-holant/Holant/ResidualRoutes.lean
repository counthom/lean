import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Ring.Periodic

/-!
# Periodic routes of oriented factors

Projected names can agree in different sectors. We take shift orbits
on the range of the naming map, counting a period once even in that
case. Reversal has no fixed orbit, including on loop incidences.
-/

namespace Holant.Residual
open Classical Equiv MulAction
noncomputable section

variable {X A E : Type}

abbrev Cycles (σ : Perm X) := orbitRel.Quotient (Subgroup.zpowers σ) X

def cycle (σ : Perm X) (x : X) : Cycles σ := Quotient.mk _ x

theorem cycle_eq (σ : Perm X) (x y : X) :
    cycle σ x = cycle σ y ↔ ∃ k : ℤ, (σ ^ k) y = x := by
  rw [cycle, cycle, Quotient.eq, orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, he⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨k, he⟩
  · rintro ⟨k, he⟩
    exact ⟨⟨σ ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, he⟩

theorem total_period [Fintype X] (σ : Perm X) :
    (∑ c : Cycles σ, Function.minimalPeriod σ c.out) = Fintype.card X := by
  have he := Fintype.card_congr (selfEquivSigmaOrbits (Subgroup.zpowers σ) X)
  rw [Fintype.card_sigma] at he
  refine Eq.trans ?_ he.symm
  exact Finset.sum_congr rfl fun c _ => minimalPeriod_eq_card σ c.out

/-- Raw states are oriented factors with their sectors. The only choices
needed are one allowed forward step and the opposite orientation. -/
structure Names (A E : Type) where
  path : A → ℤ → E
  next : A → A
  flip : A → A
  rev : E → E
  involution : Function.Involutive rev
  free : ∀ e, rev e ≠ e
  step : ∀ a n, path (next a) n = path a (n + 1)
  turn : ∀ a n, path (flip a) n = rev (path a (-n))
  reduced : ∀ a n, path a (n + 1) ≠ rev (path a n)

namespace Names
variable (t : Names A E)

abbrev Name := Set.range t.path

def name (a : A) : t.Name := ⟨t.path a, a, rfl⟩

def shift (x : t.Name) : t.Name := ⟨fun n => x.val (n + 1), by
  obtain ⟨p, ⟨a, rfl⟩⟩ := x
  exact ⟨t.next a, funext (t.step a)⟩⟩

def reverse (x : t.Name) : t.Name := ⟨fun n => t.rev (x.val (-n)), by
  obtain ⟨p, ⟨a, rfl⟩⟩ := x
  exact ⟨t.flip a, funext (t.turn a)⟩⟩

theorem reverse_reverse (x : t.Name) : t.reverse (t.reverse x) = x := by
  apply Subtype.ext
  funext n
  exact (congrArg (fun m => t.rev (t.rev (x.val m))) (neg_neg n)).trans (t.involution _)

theorem shift_injective : Function.Injective t.shift := by
  intro x y he
  apply Subtype.ext
  funext n
  have h : x.val (n - 1 + 1) = y.val (n - 1 + 1) :=
    congrArg (fun z : t.Name => z.val (n - 1)) he
  simpa only [sub_add_cancel] using h

/-- Reflection about an edge would fix an incidence. Reflection about a
vertex would traverse the same edge immediately in the other direction. -/
theorem no_reflection (x : t.Name) (k : ℤ) :
    ¬ ∀ n : ℤ, x.val (n + k) = (t.reverse x).val n := by
  obtain ⟨p, ⟨a, rfl⟩⟩ := x
  intro h
  let m := k / 2
  have he : t.path a (-m + k) = t.rev (t.path a (- -m)) := h (-m)
  rw [neg_neg] at he
  rcases (show -m + k = m ∨ -m + k = m + 1 by dsimp [m]; omega) with hh | hh
  · rw [hh] at he
    exact t.free _ he.symm
  · rw [hh] at he
    exact t.reduced a m he

variable [Fintype A]

def perm : Perm t.Name :=
  Equiv.ofBijective t.shift ⟨t.shift_injective, Finite.surjective_of_injective t.shift_injective⟩

theorem pow_apply (k : ℤ) (x : t.Name) (n : ℤ) :
    ((t.perm ^ k) x).val n = x.val (n + k) := by
  induction k using Int.induction_on generalizing x n with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, ih, ← add_assoc]
    rfl
  | pred k ih =>
    rw [zpow_sub_one, Perm.mul_apply, ih]
    have he := congrArg (fun p : t.Name => p.val (n + (-↑k - 1)))
      (t.perm.apply_symm_apply x)
    change (t.perm⁻¹ x).val (n + (-↑k - 1) + 1) = _ at he
    rw [show n + (-↑k - 1) + 1 = n + -↑k by omega] at he
    exact he

theorem periodic (x : t.Name) (n : ℤ) :
    x.val (n + Function.minimalPeriod t.perm x) = x.val n := by
  rw [← t.pow_apply, zpow_natCast, Perm.coe_pow]
  exact congrArg (fun y : t.Name => y.val n) (Function.isPeriodicPt_minimalPeriod t.perm x)

theorem period_positive (x : t.Name) : 0 < Function.minimalPeriod t.perm x :=
  Nat.pos_of_ne_zero (minimalPeriod_pos t.perm x).out

theorem period_bound :
    (∑ c : Cycles t.perm, Function.minimalPeriod t.perm c.out) ≤ Fintype.card A := by
  rw [total_period]
  exact Fintype.card_range_le _

theorem reverse_cycle {x y : t.Name}
    (h : cycle t.perm x = cycle t.perm y) :
    cycle t.perm (t.reverse x) = cycle t.perm (t.reverse y) := by
  obtain ⟨k, rfl⟩ := (cycle_eq _ _ _).mp h
  refine (cycle_eq _ _ _).mpr ⟨-k, Subtype.ext ?_⟩
  funext n
  rw [t.pow_apply]
  change t.rev (y.val (-(n + -k))) = t.rev (((t.perm ^ k) y).val (-n))
  rw [t.pow_apply, show -(n + -k) = -n + k by omega]

theorem reverse_distinct (x : t.Name) : cycle t.perm (t.reverse x) ≠ cycle t.perm x := by
  intro he
  obtain ⟨k, hk⟩ := (cycle_eq _ _ _).mp he
  exact t.no_reflection x k fun n => by rw [← t.pow_apply, hk]

def opposite : Cycles t.perm → Cycles t.perm :=
  Quotient.map t.reverse (fun _ _ h => Quotient.exact (t.reverse_cycle (Quotient.sound h)))

theorem opposite_involution : Function.Involutive t.opposite := by
  intro c
  induction c using Quotient.inductionOn with
  | _ x => exact congrArg (cycle t.perm) (t.reverse_reverse x)

theorem opposite_free (c : Cycles t.perm) : t.opposite c ≠ c := by
  induction c using Quotient.inductionOn with
  | _ x => exact t.reverse_distinct x

def oriented (c : Cycles t.perm) :=
  Fintype.equivFin _ c < Fintype.equivFin _ (t.opposite c)

theorem choose_direction (c : Cycles t.perm) : t.oriented (t.opposite c) ↔ ¬t.oriented c := by
  unfold oriented
  rw [t.opposite_involution c, not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left (fun h => t.opposite_free c
    ((Fintype.equivFin _).injective h)))

/-- For an assignment, presence propagates around each shift cycle.
The input map sends an active position to its successor, whose sector
may differ from the one selected by the arbitrary map `next`. -/
theorem all_or_none (P : A → Prop)
    (hu : ∀ a b, P a → P b → t.path a = t.path b → a = b)
    (hs : ∀ a, P a → ∃ b, P b ∧ ∀ n, t.path b n = t.path a (n + 1))
    (c : Cycles t.perm) :
    (¬ ∃ a, P a ∧ cycle t.perm (t.name a) = c) ∨
    ∀ x : t.Name, cycle t.perm x = c → ∃! a, P a ∧ t.name a = x := by
  by_cases he : ∃ a, P a ∧ cycle t.perm (t.name a) = c
  · right
    obtain ⟨a, ha, rfl⟩ := he
    have reach (k : ℕ) : ∃ b, P b ∧ t.name b = (t.perm ^ k) (t.name a) := by
      induction k with
      | zero => exact ⟨a, ha, by simp⟩
      | succ k ih =>
        obtain ⟨b, hb, he⟩ := ih
        obtain ⟨d, hd, he'⟩ := hs b hb
        rw [pow_succ', Perm.mul_apply, ← he]
        exact ⟨d, hd, Subtype.ext (funext he')⟩
    intro x hx
    have h : t.perm.SameCycle (t.name a) x := (cycle_eq _ _ _).mp hx
    obtain ⟨k, _, rfl⟩ := h.exists_pow_eq'
    obtain ⟨b, hb, he⟩ := reach k
    exact ⟨b, ⟨hb, he⟩, fun d hd => hu _ _ hd.1 hb (congrArg Subtype.val (hd.2.trans he.symm))⟩
  · exact Or.inl he

private theorem eq_emod (u : ℤ → E) (p : ℤ) (h : Function.Periodic u p) (n : ℤ) :
    u n = u (n % p) := by
  have he := h.zsmul (n / p) (n % p)
  rwa [zsmul_eq_mul, Int.cast_id, mul_comm, Int.emod_add_mul_ediv] at he

/-- It suffices to inspect a bounded forward segment of each name, even
for agreement at all negative positions. -/
theorem finite_test (x y : t.Name) :
    x = y ↔ ∀ n : ℤ, 0 ≤ n → n < (Fintype.card A : ℤ) ^ 2 → x.val n = y.val n := by
  refine ⟨fun h _ _ _ => by rw [h], fun h => ?_⟩
  let q (u : t.Name) : ℤ := ↑(Function.minimalPeriod t.perm u)
  have hp (u : t.Name) : 0 < q u := Int.natCast_pos.mpr (t.period_positive u)
  have hb (u : t.Name) : q u ≤ (Fintype.card A : ℤ) :=
    Int.ofNat_le.mpr (Function.minimalPeriod_le_card.trans (Fintype.card_range_le _))
  have he (u : t.Name) : Function.Periodic u.val (q u) := t.periodic u
  let p := q x * q y
  have hpos : 0 < p := mul_pos (hp _) (hp _)
  have hle : p ≤ (Fintype.card A : ℤ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (hb _) (hb _) (hp _).le (Int.natCast_nonneg _)
  have hx : Function.Periodic x.val p := by
    simpa only [p, Int.cast_id, mul_comm] using (he x).int_mul (q y)
  have hy : Function.Periodic y.val p := by
    simpa only [p, Int.cast_id] using (he y).int_mul (q x)
  apply Subtype.ext
  funext n
  rw [eq_emod _ _ hx n, eq_emod _ _ hy n]
  exact h _ (Int.emod_nonneg _ hpos.ne') ((Int.emod_lt_of_pos _ hpos).trans_le hle)

end Names

/-- Counting only nontrivial tensor factors gives the logarithmic bound. -/
theorem factors_bound [Fintype X] (sizes : X → ℕ) (h : ∀ x, 2 ≤ sizes x) :
    Fintype.card X ≤ Nat.log 2 (∏ x, sizes x) := by
  have he : 2 ^ Fintype.card X ≤ ∏ x, sizes x := by
    simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun _ => 2)
      (g := sizes) (fun x _ => h x))
  have hp : 0 < ∏ x, sizes x := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) _) he
  exact (Nat.le_log_iff_pow_le (by decide) hp.ne').mpr he

theorem sector_period_bound {I : Type} [Fintype I] {F : I → Type} [∀ i, Fintype (F i)]
    (t : Names (Σ i, F i) E) (sizes : ∀ i, F i → ℕ) (h : ∀ i f, 2 ≤ sizes i f) :
    (∑ c : Cycles t.perm, Function.minimalPeriod t.perm c.out) ≤
      ∑ i, Nat.log 2 (∏ f, sizes i f) := by
  apply t.period_bound.trans
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum fun i _ => factors_bound _ (h i)

end
end Holant.Residual

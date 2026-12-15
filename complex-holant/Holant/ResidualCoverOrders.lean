import Holant.ResidualCoverPermutations

/-!
# Orders of prescribed walks in finite covers

Assigning sheet permutations to the directed edges with inverse
permutations in reverse defines a cover over any choice of endpoints.
The product of the one-word permutation groups, acting by translations,
gives the divisibility conclusion on every sheet simultaneously.
-/

namespace Holant.Residual.Cover
open Classical Equiv Function
noncomputable section

variable {A I G H : Type}

theorem read_hom [Group G] [Group H] (ρ : A → G) (f : G →* H) (w : List A) :
    read (fun a => f (ρ a)) w = f (read ρ w) := by
  induction w with
  | nil => rw [read, read, map_one]
  | cons a w ih => rw [read, read, ih, map_mul]

def segment (f : ℕ → A) (m : ℕ) := (List.range m).map f

theorem segment_next (f : ℕ → A) (m : ℕ) : segment f (m + 1) = segment f m ++ [f m] := by
  simp [segment, List.range_succ]

theorem period_mul {f : ℕ → A} {n : ℕ} (h : Periodic f n) (k : ℕ) : Periodic f (k * n) := by
  simpa only [nsmul_eq_mul, Nat.cast_id] using h.nsmul k

theorem period_cast {f : ℕ → A} {n : ℕ} (h : Periodic f n) (m : ℕ) :
    f (m : ZMod n).val = f m := by
  rw [ZMod.val_natCast]
  have he := period_mul h (m / n) (m % n)
  rwa [mul_comm (m / n), Nat.mod_add_div, eq_comm] at he

namespace Directions
variable (d : Directions A) [Fintype A]

/-- A nonempty periodic sequence with no backtracking, also across the
join, after finitely many cancellations and changes of starting point. -/
def HasCore (w : List A) :=
  ∃ (n : ℕ) (f : ℕ → A), 0 < n ∧ Periodic f n ∧
    (∀ i, f (i + 1) ≠ d.rev (f i)) ∧ d.Reduces w (segment f n)

theorem one_word {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {f : ℕ → A} (hp : Periodic f n)
    (hr : ∀ i, f (i + 1) ≠ d.rev (f i)) :
    ∃ ρ : A → Perm (ZMod (k * n)), (∀ a, ρ (d.rev a) = (ρ a)⁻¹) ∧
      ∀ m : ℕ, read ρ (segment f n) ^ m = 1 → k ∣ m := by
  let N := k * n
  have hn' : NeZero N := ⟨(Nat.mul_pos hk hn).ne'⟩
  let label (x : ZMod N) := f x.val
  have hc (i : ℕ) : label (i : ZMod N) = f i := period_cast (period_mul hp k) _
  have he (x : ZMod N) : label (x + 1) ≠ d.rev (label x) := by
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_succ, hc, hc]
    exact hr _
  obtain ⟨ρ, hrev, hs⟩ := d.realize (Equiv.addRight (1 : ZMod N)) label he
  have step (i : ℕ) : ρ (f i) (i : ZMod N) = (i : ZMod N) + 1 := by
    rw [← hc]
    exact hs _
  have start (s m : ℕ) :
      read ρ (segment f m) (↑(s * n) : ZMod N) = ↑(s * n + m) := by
    induction m with
    | zero => simp [segment, read]
    | succ m ih =>
      have hh : f (s * n + m) = f m := by rw [Nat.add_comm]; exact period_mul hp s m
      rw [segment_next, read_append, read_single, Perm.mul_apply, ih, ← hh, step,
        ← Nat.cast_succ]
      rfl
  have lap (m : ℕ) : (read ρ (segment f n) ^ m) 0 = (↑(m * n) : ZMod N) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Perm.mul_apply, ih, start, Nat.succ_mul]
  refine ⟨ρ, hrev, fun m hm => ?_⟩
  have hz := lap m
  rw [hm, Perm.one_apply] at hz
  exact Nat.dvd_of_mul_dvd_mul_right hn ((ZMod.natCast_eq_zero_iff _ _).mp hz.symm)

theorem HasCore.realize {d : Directions A} {w : List A} (h : d.HasCore w) {k : ℕ} (hk : 0 < k) :
    ∃ (X : Type) (_ : Fintype X) (ρ : A → Perm X), (∀ a, ρ (d.rev a) = (ρ a)⁻¹) ∧
      ∀ m : ℕ, read ρ w ^ m = 1 → k ∣ m := by
  obtain ⟨n, f, hn, hp, hr, he⟩ := h
  have hn' : NeZero (k * n) := ⟨(Nat.mul_pos hk hn).ne'⟩
  obtain ⟨ρ, hrev, hρ⟩ := d.one_word hn hk hp hr
  exact ⟨_, inferInstance, ρ, hrev, fun m hm => hρ m ((he.powers hrev m).mp hm)⟩

/-- A common finite sheet set for any finite list of orders.
Every positive return time is divisible by the prescribed order. -/
theorem orders_in_covers [Fintype I] (w : I → List A) (k : I → ℕ)
    (h : ∀ i, d.HasCore (w i)) (hk : ∀ i, 0 < k i) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (ρ : A → Perm X),
      (∀ a, ρ (d.rev a) = (ρ a)⁻¹) ∧
      ∀ i x, (∃ m : ℕ, 0 < m ∧ (read ρ (w i) ^ m) x = x) ∧
        ∀ m : ℕ, (read ρ (w i) ^ m) x = x → k i ∣ m := by
  choose B b σ hrev hσ using fun i => (h i).realize (hk i)
  let G := ∀ i, Perm (B i)
  let ρ (a : A) : G := fun i => σ i a
  let T := MulAction.toPermHom G G
  let τ (a : A) := T (ρ a)
  have he (a : A) : τ (d.rev a) = (τ a)⁻¹ := by
    have hh : ρ (d.rev a) = (ρ a)⁻¹ := funext fun i => hrev _ _
    exact (congrArg T hh).trans (map_inv T _)
  have hcomp (u : List A) (i : I) : read ρ u i = read (σ i) u := by
    induction u with
    | nil => rfl
    | cons a u ih => rw [read, read, Pi.mul_apply, ih]
  refine ⟨G, inferInstance, inferInstance, τ, he, fun i x => ⟨?_, ?_⟩⟩
  · exact ⟨_, orderOf_pos (read τ (w i)), by rw [pow_orderOf_eq_one, Perm.one_apply]⟩
  · intro m hm
    rw [show τ = _ from rfl, read_hom, ← map_pow] at hm
    change (read ρ (w i) ^ m) * x = x at hm
    have hh : read ρ (w i) ^ m = 1 := mul_right_cancel (hm.trans (one_mul _).symm)
    have hz := congrFun hh i
    rw [Pi.pow_apply, hcomp, Pi.one_apply] at hz
    exact hσ i _ hz

end Directions
end
end Holant.Residual.Cover

import Holant.ResidualCoverOrders

/-!
# Killing every residual holonomy in one further cover

A state is an oriented travelling atom. Crossing its wire and taking
its mate gives the successor. The cover step moves the sheet by that
wire alone. The conclusion applies to every return on the lifted
permutation, including returns longer than a primitive circuit.
-/

namespace Holant.Residual.Cover
open Classical Equiv Function
noncomputable section

variable {A D X G : Type}

theorem read_periodic [Group G] (ρ : A → G) {f : ℕ → A} {n : ℕ}
    (hp : Periodic f n) (k : ℕ) :
    read ρ (segment f (n * k)) = read ρ (segment f n) ^ k := by
  induction k with
  | zero => simp [segment, read]
  | succ k ih =>
    have he : segment f (n * (k + 1)) = segment f n ++ segment f (n * k) := by
      have hh : f ∘ (fun j => n + j) = f := by
        ext i; rw [Function.comp_apply, Nat.add_comm, hp i]
      rw [Nat.mul_succ, Nat.add_comm]
      unfold segment
      rw [List.range_add, List.map_append, List.map_map, hh]
    rw [he, read_append, ih, pow_succ]

variable {d : Directions A}

structure Circuits (d : Directions A) (D : Type) where
  turn : Perm D
  edge : D → A
  reduced : ∀ u, edge (turn u) ≠ d.rev (edge u)

namespace Circuits

variable (c : Circuits d D)

/-- The only local condition is that a pair joins distinct incidences. -/
def of_mates (d : Directions A) (cross mate : Perm D) (edge : D → A)
    (hw : ∀ u, edge (cross u) = d.rev (edge u)) (hm : ∀ u, edge (mate u) ≠ edge u) :
    Circuits d D where
  turn := mate * cross
  edge := edge
  reduced u := by rw [← hw]; exact hm _

def dart (u : D) (m : ℕ) := (c.turn ^ m) u
def projected (u : D) (m : ℕ) := c.edge (c.dart u m)
def lap (u : D) := minimalPeriod c.turn u

theorem periodic (u : D) : Periodic (c.dart u) (c.lap u) := by
  have he : (c.turn ^ c.lap u) u = u := by
    rw [Perm.coe_pow]; exact isPeriodicPt_minimalPeriod c.turn u
  intro m
  rw [dart, pow_add, Perm.mul_apply, he, dart]

theorem projection (u : D) : Periodic (c.projected u) (c.lap u) :=
  fun i => congrArg c.edge (c.periodic u i)

theorem divides {u : D} {m : ℕ} (h : c.dart u m = u) : c.lap u ∣ m := by
  rw [dart, Perm.coe_pow] at h
  exact IsPeriodicPt.minimalPeriod_dvd h

theorem lap_pos [Finite D] (u : D) : 0 < c.lap u := by
  have he : c.lap u ∣ orderOf c.turn := c.divides (by simp [dart])
  exact Nat.pos_of_dvd_of_pos he (orderOf_pos _)

theorem core [Finite D] (u : D) : d.HasCore (segment (c.projected u) (c.lap u)) := by
  refine ⟨_, _, c.lap_pos u, c.projection u, fun i => ?_, .refl _⟩
  rw [projected, dart, pow_succ', Perm.mul_apply]
  exact c.reduced _

def lift (ρ : A → Perm X) : Perm (D × X) where
  toFun p := (c.turn p.1, ρ (c.edge p.1) p.2)
  invFun q := (c.turn.symm q.1, (ρ (c.edge (c.turn.symm q.1))).symm q.2)
  left_inv p := by simp
  right_inv q := by simp

theorem lift_steps (ρ : A → Perm X) (u : D) (x : X) (m : ℕ) :
    (c.lift ρ ^ m) (u, x) = (c.dart u m, read ρ (segment (c.projected u) m) x) := by
  induction m with
  | zero => simp [segment, read, dart]
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, ih, segment_next, read_append, read_single, Perm.mul_apply]
    simp only [projected, dart, pow_succ', lift, Equiv.coe_fn_mk, Perm.mul_apply]

variable [Fintype A] [Fintype D]

/-- At each starting dart the reduced products may take values in
different groups, for example matrix groups of different sizes. -/
theorem trivial_returns {K : D → Type} [∀ u, Group (K u)] (τ : ∀ u, D → K u)
    (h : ∀ u, IsOfFinOrder (read (τ u) (segment (c.dart u) (c.lap u)))) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (ρ : A → Perm X),
      (∀ a, ρ (d.rev a) = (ρ a)⁻¹) ∧
        ∀ u x (m : ℕ), (c.lift ρ ^ m) (u, x) = (u, x) →
          read (τ u) (segment (c.dart u) m) = 1 := by
  let k := fun u => orderOf (read (τ u) (segment (c.dart u) (c.lap u)))
  obtain ⟨X, hX, hn, ρ, hr, hp⟩ := d.orders_in_covers _ k c.core
    (fun u => (h u).orderOf_pos)
  refine ⟨X, hX, hn, ρ, hr, fun u x m hm => ?_⟩
  rw [lift_steps, Prod.mk.injEq] at hm
  obtain ⟨j, rfl⟩ := c.divides hm.1
  rw [read_periodic _ (c.projection u)] at hm
  obtain ⟨l, hl⟩ := (hp u x).2 j hm.2
  rw [read_periodic _ (c.periodic u), hl, pow_mul]
  change (read (τ u) (segment (c.dart u) (c.lap u)) ^ orderOf _) ^ l = 1
  rw [pow_orderOf_eq_one, one_pow]

theorem finite_returns {K : D → Type} [∀ u, Group (K u)] [∀ u, Finite (K u)]
    (τ : ∀ u, D → K u) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (ρ : A → Perm X),
      (∀ a, ρ (d.rev a) = (ρ a)⁻¹) ∧
        ∀ u x (m : ℕ), (c.lift ρ ^ m) (u, x) = (u, x) →
          read (τ u) (segment (c.dart u) m) = 1 :=
  c.trivial_returns τ (fun _ => isOfFinOrder_of_finite _)

end Circuits
end
end Holant.Residual.Cover

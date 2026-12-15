import Holant.ResidualMatchingCover
import Holant.ResidualResidueTorsion

/-!
# Removing denominators from all word scalars

A cover carries the chosen words. Orient each circuit once, and index
its local pairs by their outgoing dart. A further cover sends each
sheet across the wire before the next local pair. The sole contraction
hypothesis is integrality of the closed products on those covers.
-/

namespace Holant.Residual.Scaling.Words
open Classical Equiv Function Cover IsLocalRing
noncomputable section

variable {V E H I D K X : Type} [Field K] {p : ℕ} {d : Words I V E H} {n : I → ℕ}

def directions (E : Type) : Directions (E × Bool) where
  rev a := (a.1, !a.2)
  involution := by rintro ⟨e, b⟩; simp
  free := by rintro ⟨e, b⟩; cases b <;> simp

abbrev End (d : Words I V E H) (n : I → ℕ) :=
  Σ a : E × Bool, d.Copies n (d.endpoint a.2 a.1)

def Lift.cross (L : d.Lift n) : d.End n → d.End n
  | ⟨(e, true), x⟩ => ⟨(e, false), L.wire e x⟩
  | ⟨(e, false), x⟩ => ⟨(e, true), (L.wire e).symm x⟩

theorem Lift.reverse (L : d.Lift n) (x : d.End n) :
    (L.cross x).1 = (directions E).rev x.1 := by
  rcases x with ⟨⟨e, p⟩, x⟩
  cases p <;> rfl

theorem Lift.fixed_sector (L : d.Lift n) (x : d.End n) :
    d.tag n (L.cross x).1.2 (L.cross x).1.1 (L.cross x).2 = d.tag n x.1.2 x.1.1 x.2 := by
  rcases x with ⟨⟨e, p⟩, x⟩
  cases p with
  | true => exact L.preserves e x
  | false =>
    have he := (L.preserves e ((L.wire e).symm x)).symm
    rw [Equiv.apply_symm_apply] at he
    exact he

/-- Each dart represents a local pair read in one chosen direction. -/
structure Pairs (L : d.Lift n) (D : Type) where
  entry : D → d.End n
  exit : D → d.End n
  localPair : ∀ u, (entry u).2.val = (exit u).2.val
  separate : ∀ u, (exit u).1 ≠ (entry u).1
  next : Perm D
  wire : ∀ u, entry (next u) = L.cross (exit u)

variable {L : d.Lift n}

def Pairs.circuits (g : Pairs L D) : Circuits (directions E) D where
  turn := g.next
  edge u := (g.exit u).1
  reduced u := by
    have h := g.separate (g.next u)
    rw [g.wire, L.reverse] at h
    exact h

/-- One start on each circuit of a lifted permutation. -/
def Starts (σ : Perm D) (s : Finset D) :=
  ∀ x : D, ∃! y, y ∈ s ∧ ∃ m : ℕ, (σ ^ m) y = x

variable [CharZero K] (O : ValuationSubring K)

structure Data (L : d.Lift n) (p : ℕ) where
  dart : Type
  finite : Fintype dart
  pairs : Pairs L dart
  dim : dart → ℕ
  bound : ∀ u, 0 < dim u ∧ dim u < p
  matrix : ∀ u, dart → Cover.GL O (dim u)
  algebraic : ∀ u v i j, IsAlgebraic ℚ ((matrix u v).val i j : K)

attribute [instance] Data.finite

namespace Data
variable {O} (g : Data O L p) (ρ : E × Bool → Perm X)

def step := g.pairs.circuits.lift ρ

def factor (y : g.dart × X) : O :=
  g.pairs.circuits.circuitTrace g.dim g.matrix y.1 (minimalPeriod (g.step ρ) y)

theorem factor_unit (h : g.pairs.circuits.TraceUnits g.dim g.matrix ρ) (y : g.dart × X) :
    IsUnit (g.factor ρ y) := by
  apply h y.1 y.2
  rw [Perm.coe_pow]
  exact isPeriodicPt_minimalPeriod (g.step ρ) y

variable [Fintype I]

def value [Fintype X] (a : I → K) (s : Finset (g.dart × X)) :=
  (∏ i, a i ^ n i) ^ Fintype.card X * ∏ y : s, (g.factor ρ y.val : K)

def IntegralCovers (a : I → K) :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (ρ : E × Bool → Perm X),
    (∀ e, ρ ((directions E).rev e) = (ρ e)⁻¹) →
    ∃ s, Starts (g.step ρ) s ∧ g.value ρ a s ∈ O

variable [Fintype E] [CharP (ResidueField O) p]

theorem scalar_product (hp : p.Prime) {a : I → K} (hc : g.IntegralCovers a) :
    (∏ i, a i ^ n i) ∈ O := by
  obtain ⟨X, hX, hn, σ, hr, hu⟩ := g.pairs.circuits.algebraic_trace_units O g.dim g.matrix
    hp g.bound g.algebraic
  obtain ⟨s, _, h⟩ := hc X σ hr
  exact remove_units O (Fintype.card_pos (α := X)) (fun y : s => g.factor σ y.val)
    (fun y => g.factor_unit σ hu y.val) h

end Data

/-- The sector-scalar assertion for algebraic words over any
algebraically closed field with a valuation of residue characteristic p. -/
theorem integral_scalars [Fintype I] [Fintype E] [Fintype H] [IsAlgClosed K]
    [CharP (ResidueField O) p] (hp : p.Prime) (d : Words I V E H) (a : I → K)
    (hn : ∀ i, a i ≠ 0) (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hc : ∀ n, ∀ L : d.Lift n, ∃ g : Data O L p, g.IntegralCovers a) :
    ∃ c : E × H → K, (∀ h, c h ≠ 0) ∧
      ∀ i, Coordinates.shifted d.incidence a c i ∈ O := by
  apply algebraic_scaling O hp a d.incidence hn ha
  intro n hb
  obtain ⟨L⟩ := (d.balanced_iff n).mp hb
  obtain ⟨g, hg⟩ := hc n L
  exact g.scalar_product hp hg

end
end Holant.Residual.Scaling.Words

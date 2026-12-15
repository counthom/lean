import Holant.ResidualCircuitNetwork

/-!
# Integral sector scalings from ordinary sums over paired networks

At every lifted vertex the local value is the word scalar times one
entry of each local pair. We sum the product of those local values over
all wire indices. The circuit formula is derived from this definition.
-/

namespace Holant.Residual.Scaling.Words
open Classical Equiv Function Cover IsLocalRing
noncomputable section

variable {V E H I K X : Type} [Field K] [CharZero K]
  {p : ℕ} {d : Words I V E H} {n : I → ℕ} {L : d.Lift n}

structure Network (O : ValuationSubring K) (L : d.Lift n) (p : ℕ) where
  dart : Type
  finite : Fintype dart
  pairs : Pairs L dart
  dim : dart → ℕ
  bound : ∀ u, 0 < dim u ∧ dim u < p
  stable : ∀ u, dim (pairs.next u) = dim u
  M : ∀ u, Cover.GL O (dim u)
  algebraic : ∀ u i j, IsAlgebraic ℚ ((M u).val i j : K)

attribute [instance] Network.finite

namespace Network
variable {O : ValuationSubring K}

def resize {m : ℕ} (M : Cover.GL O m) (k : ℕ) : Cover.GL O k :=
  if h : m = k then h ▸ M else 1

omit [CharZero K] in
theorem resize_entry {m k : ℕ} (M : Cover.GL O m) (h : m = k) (i j : Fin m) :
    (resize M k).val (Fin.cast h i) (Fin.cast h j) = M.val i j := by
  subst k
  simp [resize]

theorem resize_algebraic {m : ℕ} (M : Cover.GL O m)
    (h : ∀ i j, IsAlgebraic ℚ (M.val i j : K)) (k : ℕ) (i j : Fin k) :
    IsAlgebraic ℚ ((resize M k).val i j : K) := by
  by_cases he : m = k
  · subst k
    simpa [resize] using h i j
  · rw [resize, dite_eq_right he, Units.val_one, Matrix.one_apply]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

variable (g : Network O L p) (ρ : E × Bool → Perm X)

abbrev data : Data O L p where
  dart := g.dart
  finite := g.finite
  pairs := g.pairs
  dim := g.dim
  bound := g.bound
  matrix u v := resize (g.M v) (g.dim u)
  algebraic _ v := resize_algebraic _ (g.algebraic v) _

abbrev step := g.pairs.circuits.lift ρ
abbrev size (y : g.dart × X) := g.dim y.1

theorem constant (y : g.dart × X) : g.size (g.step ρ y) = g.size y := g.stable _

def lifted (y z : g.dart × X) := resize (g.M z.1) (g.dim y.1)

theorem aligned : Starts.Aligned g.size (g.constant ρ) (g.lifted (X := X)) := by
  intro u k i j
  unfold lifted
  rw [resize_entry, resize, dite_eq_left rfl]

theorem first (y : g.dart × X) (k : ℕ) :
    ((g.step ρ ^ k) y).1 = g.pairs.circuits.dart y.1 k := by
  rw [step, g.pairs.circuits.lift_steps ρ y.1 y.2 k]

theorem read_steps (y : g.dart × X) (k : ℕ) :
    read (g.lifted y) (segment (fun j => (g.step ρ ^ j) y) k) =
      read (g.data.matrix y.1) (segment (g.pairs.circuits.dart y.1) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [segment_next, segment_next, read_append, read_append, read_single, read_single, ih]
    unfold lifted
    rw [g.first]

abbrev Copy (n : I → ℕ) := Σ i, Fin (n i)

def owner (y : g.dart × X) : Copy n × X := ((g.pairs.exit y.1).2.val, y.2)

abbrev Inputs (X : Type) := ∀ y : g.dart × X, Fin (g.size y)

def component (x : g.Inputs X) (y : g.dart × X) : O :=
  (g.M y.1).val (Fin.cast (g.constant ρ y) (x (g.step ρ y))) (x y)

def localValue [Fintype X] (a : I → K) (x : g.Inputs X) (z : Copy n × X) : K :=
  a z.1.1 * ∏ y : {y // g.owner y = z}, (g.component ρ x y.val : K)

variable [Fintype I]

def sum [Fintype X] (a : I → K) : K :=
  letI : DecidableEq (g.dart × X) := fun a b => Classical.propDecidable (a = b)
  ∑ x : g.Inputs X, ∏ z, g.localValue ρ a x z

variable [Fintype X]

omit [CharZero K] in
theorem scalar (a : I → K) :
    (∏ z : Copy n × X, a z.1.1) = (∏ i, a i ^ n i) ^ Fintype.card X := by
  rw [Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ, Finset.prod_pow]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem separate (a : I → K) (x : g.Inputs X) :
    (∏ z, g.localValue ρ a x z) =
      (∏ i, a i ^ n i) ^ Fintype.card X *
        O.subtype (∏ y, Starts.entry g.size (g.constant ρ) g.lifted x y) := by
  unfold localValue
  rw [Finset.prod_mul_distrib, scalar, map_prod, ← (sigmaFiberEquiv g.owner).prod_comp,
    Fintype.prod_sigma]
  apply congrArg (_ * ·)
  refine Finset.prod_congr rfl fun z _ => Finset.prod_congr rfl fun y _ => ?_
  rw [sigmaFiberEquiv_apply, Starts.entry, lifted, resize]
  simp only [dite_true]
  rfl

theorem factor (a : I → K) {s : Finset (g.dart × X)} (h : Starts (g.step ρ) s) :
    g.sum ρ a = g.data.value ρ a s := by
  have he (y : g.dart × X) := g.read_steps ρ y (minimalPeriod (g.step ρ) y)
  rw [sum, Data.value]
  simp_rw [g.separate ρ a]
  have hφ := Starts.factor g.size (g.constant ρ) g.lifted h (g.aligned ρ)
  unfold Starts.contraction at hφ
  rw [← Finset.mul_sum, ← map_sum]
  apply congrArg (_ * ·)
  refine Eq.trans (congrArg O.subtype hφ) ?_
  rw [map_prod]
  simp_rw [he]
  rfl

omit [Fintype X] in
def Integral (a : I → K) :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (ρ : E × Bool → Perm X),
    (∀ e, ρ ((directions E).rev e) = (ρ e)⁻¹) → g.sum ρ a ∈ O

omit [Fintype X] in
theorem covers {a : I → K} (h : g.Integral a) : g.data.IntegralCovers a := by
  intro X hx hn σ hr
  obtain ⟨s, hs⟩ := Starts.exist (g.step σ)
  exact ⟨s, hs, by rw [← g.factor σ a hs]; exact h X σ hr⟩

end Network

theorem integral_of_networks [Fintype I] [Fintype E] [Fintype H] [IsAlgClosed K]
    (O : ValuationSubring K) [CharP (ResidueField O) p] (hp : p.Prime)
    (d : Words I V E H) (a : I → K) (hn : ∀ i, a i ≠ 0) (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hc : ∀ n, ∀ L : d.Lift n, ∃ g : Network O L p, g.Integral a) :
    ∃ c : E × H → K, (∀ h, c h ≠ 0) ∧
      ∀ i, Coordinates.shifted d.incidence a c i ∈ O := by
  apply integral_scalars O hp d a hn ha
  intro n L
  obtain ⟨g, hg⟩ := hc n L
  exact ⟨g.data, g.covers hg⟩

end
end Holant.Residual.Scaling.Words

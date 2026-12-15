import Holant.ResidualGauge

/-!
# Integral frames and integral scalars from the original paired input

The words and all their pair labels are fixed before any basis change.
The closed-contraction hypothesis concerns only the original matrices
and scalars. A common frame on the state space works for every cover.
-/

namespace Holant.Residual
open Matrix Classical Equiv Scaling IsLocalRing
noncomputable section

variable {V G H I S E X Y : Type} {W : Words I V G H} {n : I → ℕ}
  {d : Chain.System S E X} {L : W.Lift n} {O : ValuationSubring ℂ} {p : ℕ}

namespace Chain.System.AlgebraicFrames

structure Table (F : d.AlgebraicFrames O) (hd : d.Local) where
  U : ∀ e, Cover.GL O (d.dim (d.src e))
  entry : ∀ e i j, ((U e).val i j : ℂ) =
    F.changed e (d.index (same_dim hd e) i) (d.index rfl j)

theorem Table.algebraic {F : d.AlgebraicFrames O} {hd : d.Local} (R : F.Table hd)
    (e : E) (i j : Fin (d.dim (d.src e))) : IsAlgebraic ℚ ((R.U e).val i j : ℂ) := by
  rw [R.entry]
  exact mem_algebraicClosure_iff.mp ((F.integral e).2 _ _)

end Chain.System.AlgebraicFrames

namespace Scaling.Words.Network

variable (g : Network O L p) (ρ : G × Bool → Perm Y)

def operators : Gauge.Steps (g.step ρ) (fun u => Fin (g.size u)) :=
  fun u => Matrix.of fun i j => ((g.M u.1).val (Fin.cast (g.constant ρ u) i) j : ℂ)

theorem contract [Fintype I] [Fintype Y] (a : I → ℂ) :
    g.sum ρ a = (∏ i, a i ^ n i) ^ Fintype.card Y * Gauge.contract (g.step ρ) (g.operators ρ) := by
  rw [sum, Gauge.contract, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [g.separate, map_prod]
  apply congrArg (_ * ·)
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [Starts.entry, lifted, resize, dite_eq_left rfl]
  rfl

end Scaling.Words.Network

/-- Each word contains a finite family of local pairs. The label of
each pair specifies a single transition of the state graph. -/
structure Catalogue (I E : Type) where
  pair : I → Type
  finite : ∀ i, Fintype (pair i)
  label : ∀ i, pair i → E

attribute [instance] Catalogue.finite

namespace Catalogue
open Chain.System
variable (T : Catalogue I E)

abbrev Darts (n : I → ℕ) := Σ z : Words.Network.Copy n, T.pair z.1

def transition (u : T.Darts n) := T.label u.1.1 u.2

def cost (c : E → ℂ) (i : I) := ∏ j, c (T.label i j)

def adjust (c : E → ℂ) (a : I → ℂ) (i : I) := a i / T.cost c i

theorem cost_ne {c : E → ℂ} (h : ∀ e, c e ≠ 0) (i : I) : T.cost c i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => h _

theorem cost_mem {c : E → ℂ} (h : ∀ e, c e ∈ algNumbers) (i : I) : T.cost c i ∈ algNumbers :=
  algNumbers.prod_mem fun _ _ => h _

/-- A matching of all occurrences, joined by the wires of the
sector-compatible cover. The state already includes its sector. -/
structure Layout (d : Chain.System S E X) (L : W.Lift n) where
  pairs : Words.Pairs L (T.Darts n)
  atCopy : ∀ u, (pairs.exit u).2.val = u.1
  aligned : ∀ u, d.dst (T.transition u) = d.src (T.transition (pairs.next u))

variable [Fintype I]

theorem total_cost (n : I → ℕ) (c : E → ℂ) :
    (∏ u : T.Darts n, c (T.transition u)) = ∏ i, (T.cost c i) ^ n i := by
  rw [Fintype.prod_sigma, Fintype.prod_sigma]
  change (∏ i, ∏ _ : Fin (n i), T.cost c i) = _
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem cancel_cost [Fintype Y] (n : I → ℕ) (c : E → ℂ) (a : I → ℂ)
    (hc : ∀ e, c e ≠ 0) :
    (∏ i, T.adjust c a i ^ n i) ^ Fintype.card Y *
      (∏ y : T.Darts n × Y, c (T.transition y.1)) =
      (∏ i, a i ^ n i) ^ Fintype.card Y := by
  rw [Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ, Finset.prod_pow]
  rw [total_cost, ← mul_pow, ← Finset.prod_mul_distrib]
  apply congrArg (· ^ Fintype.card Y)
  exact Finset.prod_congr rfl fun i _ =>
    by rw [← mul_pow, adjust, div_mul_cancel₀ _ (T.cost_ne hc _)]

namespace Layout

variable {T} (g : T.Layout d L) (ρ : G × Bool → Perm Y)

abbrev step := g.pairs.circuits.lift ρ

def source (y : T.Darts n × Y) := d.src (T.transition y.1)

def original : Gauge.Steps (g.step ρ) (fun y => d.D (source (d := d) y)) :=
  fun y => d.along (T.transition y.1) _ (g.aligned y.1)

/-- The closed sum, with one scalar per occurrence of a word. -/
def closed [Fintype Y] (a : I → ℂ) :=
  (∏ i, a i ^ n i) ^ Fintype.card Y * Gauge.contract (g.step ρ) (g.original ρ)

def Integral (a : I → ℂ) :=
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (ρ : G × Bool → Perm Y),
    (∀ e, ρ ((Words.directions G).rev e) = (ρ e)⁻¹) → g.closed ρ a ∈ O

variable {F : d.AlgebraicFrames O} {hd : d.Local} (R : F.Table hd)
  (hp : ∀ e, d.dim (d.src e) < p)

abbrev network : Words.Network O L p where
  dart := T.Darts n
  finite := inferInstance
  pairs := g.pairs
  dim u := d.dim (d.src (T.transition u))
  bound u := ⟨d.positive _, hp _⟩
  stable u := by rw [← g.aligned, same_dim hd]
  M u := R.U (T.transition u)
  algebraic u := R.algebraic _

variable [Fintype Y]

theorem rebase :
    Gauge.contract (g.step ρ) ((g.network R hp).operators ρ) =
      (∏ y : T.Darts n × Y, F.c (T.transition y.1)) * Gauge.contract (g.step ρ) (g.original ρ) := by
  rw [← Gauge.contract_scale]
  refine Gauge.rebase (I := fun u : T.Darts n × Y => d.D (d.src (T.transition u.1)))
    (J := fun u : T.Darts n × Y => Fin (d.dim (d.src (T.transition u.1))))
    (g.step ρ) (fun u => F.c (T.transition u.1) • g.original ρ u)
    ((g.network R hp).operators ρ)
    (fun u => F.forward (d.src (T.transition u.1)))
    (fun u => F.backward (d.src (T.transition u.1)))
    (fun u => F.forward_back (d.src (T.transition u.1)))
    (fun u => F.back_forward (d.src (T.transition u.1))) ?_
  intro u
  have he := F.intertwines hd (T.transition u.1) _ (g.aligned u.1)
    ((g.network R hp).constant ρ u)
  refine Eq.trans ?_ he
  apply congrArg (_ * ·)
  exact Matrix.ext fun i j => R.entry _ _ _

theorem unchanged (a : I → ℂ) :
    (g.network R hp).sum ρ (T.adjust F.c a) = g.closed ρ a := by
  rw [Words.Network.contract, closed]
  change _ * Gauge.contract (g.step ρ) ((g.network R hp).operators ρ) = _
  rw [g.rebase ρ R hp, ← mul_assoc, T.cancel_cost n F.c a (fun e => (F.scalar e).1)]

omit [Fintype Y] in
theorem integral {a : I → ℂ} (h : g.Integral (O := O) a) :
    (g.network R hp).Integral (T.adjust F.c a) := by
  intro Y hy _ σ hσ
  rw [g.unchanged σ R hp]
  exact h Y σ hσ

end Layout

variable [Fintype S] [Fintype E] [DecidableEq S] [Fintype G] [Fintype H]
  [CharP (ResidueField O) p]

/-- Joint conclusion of integral transport and sector scaling.
Only the original, unscaled closed sums are assumed integral. -/
theorem integral (W : Words I V G H) (a : I → ℂ)
    (hn : ∀ i, a i ≠ 0) (ha : ∀ i, a i ∈ algNumbers)
    (hd : d.Local) (ht : d.Tested) (hk : ∀ e, Over algNumbers (d.word e).matrix)
    (hb : d.Balanced) (hr : d.Boundaries O)
    (hp : p.Prime) (hs : ∀ e, d.dim (d.src e) < p)
    (hc : ∀ n, ∀ L : W.Lift n, ∃ g : T.Layout d L, g.Integral (O := O) a) :
    ∃ (F : d.AlgebraicFrames O) (z : G × H → ℂ), (∀ h, z h ≠ 0) ∧
      ∀ i, Coordinates.shifted W.incidence (T.adjust F.c a) z i ∈ O := by
  obtain ⟨F⟩ := d.frames hd ht hk hb hr
  obtain ⟨U, hU⟩ := F.choose_matrices hd
  let R : F.Table hd := ⟨U, hU⟩
  refine ⟨F, ?_⟩
  apply Words.integral_of_networks O hp W (T.adjust F.c a)
  · exact fun i => div_ne_zero (hn i) (T.cost_ne (fun e => (F.scalar e).1) i)
  · intro i
    exact mem_algebraicClosure_iff.mp
      (algNumbers.div_mem (ha i) (T.cost_mem (fun e => (F.scalar e).2) i))
  · intro n L
    obtain ⟨g, hg⟩ := hc n L
    exact ⟨g.network R hs, g.integral R hs hg⟩

end Catalogue
end
end Holant.Residual

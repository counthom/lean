import Holant.ResidualCircuitSum
import Holant.ResidualRoutes

/-!
# Factoring the full sum over a paired network

One wire index is summed at every dart. Reindexing by the circuits and
the positions along them separates all sums. The dimensions can vary
between circuits, and even a single circuit may revisit a projected
position. Repeated occurrences still carry independent indices.
-/

namespace Holant.Residual.Scaling.Words
open Classical Function Equiv Cover
noncomputable section

namespace Starts

variable {D O : Type} [Fintype D] {σ : Perm D} {s : Finset D}

theorem exist (σ : Perm D) : ∃ s, Starts σ s := by
  let f (z : Cycles σ) := z.out
  have he (z : Cycles σ) : cycle σ (f z) = z := Quotient.out_eq z
  refine ⟨Finset.univ.image f, fun x => ?_⟩
  have hx : σ.SameCycle (f (cycle σ x)) x := (cycle_eq _ _ _).mp (he _).symm
  obtain ⟨i, _, hi⟩ := hx.exists_pow_eq'
  refine ⟨f (cycle σ x), ⟨Finset.mem_image_of_mem f (Finset.mem_univ _), i, hi⟩, ?_⟩
  rintro y ⟨hy, k, hk⟩
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
  have hh : cycle σ x = cycle σ (f z) :=
    (cycle_eq _ _ _).mpr ⟨(k : ℤ), by rwa [zpow_natCast]⟩
  rw [hh, he]

theorem period_pos (σ : Perm D) (u : D) : 0 < minimalPeriod σ u :=
  Nat.pos_of_ne_zero (MulAction.minimalPeriod_pos σ u).out

abbrev Places (σ : Perm D) (s : Finset D) :=
  Σ a : s, Fin (minimalPeriod σ a.val)

def visit (σ : Perm D) (s : Finset D) (p : Places σ s) := (σ ^ p.2.val) p.1.val

theorem next_visit (a : s) (j : Fin (minimalPeriod σ a.val)) :
    σ (visit σ s ⟨a,j⟩) =
      visit σ s ⟨a, Index.next (period_pos σ a.val) j⟩ := by
  change σ ((σ ^ j.val) a.val) = (σ ^ (Index.next _ j).val) a.val
  rw [← Perm.mul_apply, ← pow_succ', Index.next]
  split
  · rfl
  · next hn =>
    have he : j.val + 1 = minimalPeriod σ a.val := by omega
    rw [he, Perm.coe_pow, isPeriodicPt_minimalPeriod]
    exact (Perm.one_apply a.val).symm

omit [Fintype D] in
theorem distinct_positions (a : D) (i j : Fin (minimalPeriod σ a))
    (h : (σ ^ i.val) a = (σ ^ j.val) a) : i = j := by
  have hn (k l : Fin (minimalPeriod σ a)) (he : (σ ^ k.val) a = (σ ^ l.val) a)
      (hl : k.val < l.val) : False := by
    have hp : (σ ^ (l.val-k.val)) a = a := by
      apply (σ ^ k.val).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hl.le, he]
    rw [Perm.coe_pow] at hp
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (IsPeriodicPt.minimalPeriod_dvd hp)
    omega
  apply Fin.ext
  exact le_antisymm (le_of_not_gt (hn j i h.symm)) (le_of_not_gt (hn i j h))

theorem bijective (h : Starts σ s) : Bijective (visit σ s) := by
  constructor
  · rintro ⟨a,i⟩ ⟨b,j⟩ he
    have hab : a = b := by
      apply Subtype.ext
      exact (h (visit σ s ⟨b,j⟩)).unique ⟨a.2, i.val, he⟩ ⟨b.2, j.val, rfl⟩
    subst b
    exact congrArg (Sigma.mk a) (distinct_positions a.val i j he)
  · intro y
    obtain ⟨a, ⟨ha, n, hn⟩, _⟩ := h y
    refine ⟨⟨⟨a,ha⟩, ⟨n % minimalPeriod σ a, Nat.mod_lt _ (period_pos σ a)⟩⟩, ?_⟩
    change (σ ^ (n % minimalPeriod σ a)) a = y
    rw [Perm.coe_pow, (isPeriodicPt_minimalPeriod σ a).iterate_mod_apply, ← Perm.coe_pow, hn]

def atlas (h : Starts σ s) : Places σ s ≃ D := ofBijective _ h.bijective

variable (r : D → ℕ) (stable : ∀ u, r (σ u) = r u)
include stable

omit [Fintype D] in
theorem same (u : D) (k : ℕ) : r ((σ ^ k) u) = r u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, stable, ih]

omit stable in
abbrev Values (σ : Perm D) (s : Finset D) (r : D → ℕ) :=
  ∀ a : s, Fin (minimalPeriod σ a.val) → Fin (r a.val)

def assignments (h : Starts σ s) : (∀ u, Fin (r u)) ≃ Values σ s r :=
  (((piCongrLeft (fun u => Fin (r u)) h.atlas).symm).trans
    (piCongrRight (β₂ := fun a : Places σ s => Fin (r a.1.val))
      (fun a => finCongr (same r stable a.1.val a.2.val)))).trans
    (piCurry (fun a : s => fun _ : Fin (minimalPeriod σ a.val) => Fin (r a.val)))

theorem index (h : Starts σ s) (x : ∀ u, Fin (r u)) (a : s) (j : Fin (minimalPeriod σ a.val)) :
    (assignments r stable h x a j).val = (x (visit σ s ⟨a,j⟩)).val := rfl

variable [CommRing O] (M : ∀ u, D → Cover.GL O (r u))

/-- The diagonal family is the actual set of matrices used on the wires. -/
def entry (x : ∀ u, Fin (r u)) (u : D) :=
  (M u u).val (Fin.cast (stable u) (x (σ u))) (x u)

def contraction := ∑ x, ∏ u, entry r stable M x u

/-- All basepoints read the same matrix after identifying equal dimensions. -/
def Aligned :=
  ∀ (u : D) (n : ℕ) (i j : Fin (r ((σ ^ n) u))),
    (M u ((σ ^ n) u)).val (Fin.cast (same r stable u n) i) (Fin.cast (same r stable u n) j) =
      (M ((σ ^ n) u) ((σ ^ n) u)).val i j

theorem step (h : Starts σ s) (ha : Aligned r stable M) (x : ∀ u, Fin (r u))
    (a : s) (j : Fin (minimalPeriod σ a.val)) :
    entry r stable M x (visit σ s ⟨a,j⟩) =
      (M a.val ((σ ^ j.val) a.val)).val
        (assignments r stable h x a (Index.next (period_pos σ _) j))
        (assignments r stable h x a j) := by
  rw [entry, visit, ← ha a.val j.val]
  apply congrArg₂ ((M a.val ((σ ^ j.val) a.val)).val)
  · apply Fin.ext
    rw [index, ← next_visit]
    rfl
  · rfl

theorem factor (h : Starts σ s) (ha : Aligned r stable M) :
    contraction r stable M =
      ∏ a : s, (read (M a.val) (segment (fun k => (σ ^ k) a.val) (minimalPeriod σ a.val))).val.trace := by
  have he (a : s) := Index.trace_expansion (M a.val) (fun k => (σ ^ k) a.val) (period_pos σ a.val)
  simp_rw [he]
  rw [Fintype.prod_sum, ← (assignments r stable h).sum_comp, contraction]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← h.atlas.prod_comp, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun j _ =>
    step r stable M h ha x a j

end Starts
end
end Holant.Residual.Scaling.Words

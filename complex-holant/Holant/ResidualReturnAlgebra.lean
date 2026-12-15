import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.ModEq

/-!
# Integral return algebras from a single distinguished return

Normalize the transition determinants to one. In each realized residue
class of lengths modulo the distinguished length choose a shortest
return. Those finitely many matrices, multiplied on the right by powers
of the distinguished matrix, span the full return algebra over the
valuation ring. This argument works in any characteristic.
-/

namespace Holant.Residual
open Matrix Classical
noncomputable section

/-- Normalized returns at one state. Different returns of the same
length can have different matrices, provided the rays agree. -/
structure Returns (D K : Type) [Field K] [Fintype D] [DecidableEq D] where
  atLength : ℕ → Matrix D D K → Prop
  nil : atLength 0 1
  append : ∀ {m n P Q}, atLength m P → atLength n Q → atLength (m + n) (P * Q)
  det : ∀ {m P}, atLength m P → P.det = 1
  compare : ∀ {m P Q}, atLength m P → atLength m Q → ∃ z : K, Q = z • P

namespace Returns
variable {D K : Type} [Field K] [Fintype D] [DecidableEq D]
  (r : Returns D K) (O : ValuationSubring K)

def monoid : Submonoid (Matrix D D K) where
  carrier := {P | ∃ m, r.atLength m P}
  one_mem' := ⟨0, r.nil⟩
  mul_mem' := by
    rintro P Q ⟨m, hp⟩ ⟨n, hq⟩
    exact ⟨_, r.append hp hq⟩

def actions : Subalgebra O (Matrix D D K) :=
  Algebra.adjoin O (r.monoid : Set (Matrix D D K))

variable {r} {m n : ℕ} {P Q : Matrix D D K}

theorem mem_actions (h : r.atLength m P) : P ∈ r.actions O :=
  Algebra.subset_adjoin (show P ∈ (r.monoid : Set _) from ⟨m, h⟩)

theorem power (h : r.atLength m P) (k : ℕ) : r.atLength (m * k) (P ^ k) := by
  induction k with
  | zero => rw [Nat.mul_zero, pow_zero]; exact r.nil
  | succ k ih => rw [Nat.mul_succ, pow_succ]; exact r.append ih h

theorem scalar [Nonempty D] (hp : r.atLength m P) (hq : r.atLength m Q) :
    ∃ z : O, Q = z • P := by
  obtain ⟨c, rfl⟩ := r.compare hp hq
  have he := r.det hq
  rw [det_smul, r.det hp, mul_one] at he
  have hv : c ∈ O := by
    apply (O.valuation_le_one_iff _).mp
    apply (pow_le_one_iff_of_nonneg (show 0 ≤ O.valuation c from zero_le) (Fintype.card_ne_zero (α := D))).mp
    rw [← O.valuation.map_pow, he, map_one]
  exact ⟨⟨c, hv⟩, rfl⟩

/-- A longer return in the same residue class is the shorter one
times a power of the special return, up to an integral scalar. -/
theorem residue [Nonempty D] (hp : r.atLength m P) (hq : r.atLength n Q)
    {k : ℕ} {H : Matrix D D K} (hh : r.atLength k H) (hle : m ≤ n) (he : m ≡ n [MOD k]) :
    ∃ (z : O) (i : ℕ), Q = z • (P * H ^ i) := by
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hle).mp he
  have ha := r.append hp (power hh i)
  rw [← hi, Nat.add_sub_of_le hle] at ha
  obtain ⟨z, hz⟩ := scalar O ha hq
  exact ⟨z, i, hz⟩

/-- Finite generation over the valuation ring does not require the
valuation to be discrete. -/
theorem finite [Nonempty D] (hn : 0 < n) (hp : r.atLength n P) (hi : IsIntegral O P) :
    (r.actions O).toSubmodule.FG := by
  let C := {c : ℕ | ∃ l, l % n = c ∧ ∃ M, r.atLength l M}
  have hc : C.Finite := (Set.finite_lt_nat n).subset (by
    rintro _ ⟨l, rfl, _⟩
    exact Nat.mod_lt _ hn)
  have hf : Finite C := hc
  let len (c : C) := Nat.find c.property
  have spec (c : C) : len c % n = c.val ∧ ∃ M, r.atLength (len c) M := Nat.find_spec c.property
  choose A ha using fun c => (spec c).2
  let U := (Algebra.adjoin O {P}).toSubmodule
  let V (c : C) := U.map (LinearMap.mulLeft O (A c))
  have hs : (r.actions O).toSubmodule = ⨆ c, V c := by
    apply le_antisymm
    · rw [actions, Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.span_le]
      rintro M ⟨l, hm⟩
      let c : C := ⟨l % n, l, rfl, M, hm⟩
      have hle : len c ≤ l := Nat.find_min' c.property ⟨rfl, M, hm⟩
      obtain ⟨z, i, he⟩ := residue O (ha c) hm hp hle (spec c).1
      apply Submodule.mem_iSup_of_mem c
      rw [he]
      exact (V c).smul_mem _ ⟨P ^ i,
        (Algebra.adjoin O {P}).pow_mem (Algebra.subset_adjoin rfl) _, rfl⟩
    · apply iSup_le
      rintro c M ⟨X, hx, rfl⟩
      have he : Algebra.adjoin O {P} ≤ r.actions O :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_actions O hp))
      exact (r.actions O).mul_mem (mem_actions O (ha c)) (he hx)
  rw [hs]
  exact Submodule.fg_iSup V fun _ => hi.fg_adjoin_singleton.map _

end Returns
end
end Holant.Residual

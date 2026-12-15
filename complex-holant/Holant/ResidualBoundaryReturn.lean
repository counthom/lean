import Holant.ResidualValuedFactor

/-!
# Finding the distinguished return from one fixed-assignment contraction

Only the endpoint transfer identities on each chain enter the proof.
With an invertible full return, the commuting factor algebras exclude
same-side paths and force a permutation of the opposite endpoints.
-/

namespace Holant.Residual.Chain.System
open Matrix Measurement Classical
noncomputable section

variable {S E X I A : Type} [Fintype A] {d : System S E X}
  {O : ValuationSubring ℂ}

theorem Evaluates.append {s t u : S} {es fs : List E} {p : d.Open s t} {q : d.Open t u}
    (h : d.Evaluates es p) (g : d.Evaluates fs q) :
    ∃ r : d.Open s u, d.Evaluates (es ++ fs) r ∧ r.matrix = q.matrix * p.matrix := by
  induction h with
  | nil => exact ⟨_, g, (Matrix.mul_one _).symm⟩
  | cons e _ ih =>
    obtain ⟨r, hr, he⟩ := ih g
    refine ⟨_, .cons e hr, ?_⟩
    simp only [Segment.product, he, Matrix.mul_assoc]

/-- At one cut, distinct nontrivial atom actions commute. -/
structure Cut (d : System S E X) (A I : Type) [Fintype A] where
  state : I → S
  T : ∀ i, TraceEmbedding (d.D (state i)) A
  thick : ∀ i, Nontrivial (d.D (state i))
  disjoint : ∀ i j, i ≠ j → ∀ X Y, (T i).repr X * (T j).repr Y = (T j).repr Y * (T i).repr X

namespace Cut

variable (b : Cut d A I) (R : Sq A)

/-- A chain carrying an incoming move out of the same side of the cut. -/
def Same (i j : I) := ∀ Y, ∃ X, R * (b.T i).repr Y = R * (b.T j).repr X

/-- A nonempty chain from the input to the output, in the chosen direction. -/
def Pass (i j : I) :=
  ∃ (es : List E) (p : d.Open (b.state i) (b.state j)), d.Evaluates es p ∧ es ≠ [] ∧
    ∀ X Y, X * p.matrix = p.matrix * Y → (b.T j).repr X * R = R * (b.T i).repr Y

def Paired := ∀ i, (∃ j, j ≠ i ∧ b.Same R i j) ∨ ∃ j, b.Pass R i j

variable {b R} {i j k : I}

theorem distinct (h : ∀ Y, ∃ X, (b.T i).repr Y = (b.T j).repr X) : i = j := by
  by_contra hn
  have ht := b.thick i
  obtain ⟨u, v, huv⟩ := exists_pair_ne (d.D (b.state i))
  let Y : Sq (d.D (b.state i)) := single u u 1
  let Z : Sq (d.D (b.state i)) := single u v 1
  obtain ⟨X, he⟩ := h Z
  have hc : Y * Z = Z * Y := by
    apply (b.T i).injective
    rw [(b.T i).mul, (b.T i).mul, he, b.disjoint i j hn]
  dsimp only [Y, Z] at hc
  rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ huv.symm] at hc
  simpa using congrArg (fun M => M u v) hc

variable [DecidableEq A]

theorem Same.eq (h : b.Same R i j) (hu : IsUnit R) : i = j := by
  apply distinct (b := b)
  intro Y
  obtain ⟨X, he⟩ := h Y
  exact ⟨X, hu.mul_right_inj.mp he⟩

omit [DecidableEq A] in
theorem Pass.product {U : Sq A} (h : b.Pass R i j) (g : b.Pass U j k)
    (hd : d.Local) : b.Pass (U * R) i k := by
  obtain ⟨es, p, hp, hn, hm⟩ := h
  obtain ⟨fs, q, hq, _, ht⟩ := g
  obtain ⟨r, hr, hr'⟩ := hp.append hq
  refine ⟨_, _, hr, fun h => hn (List.append_eq_nil_iff.mp h).1, fun X Y he => ?_⟩
  rw [hr'] at he
  have hw := (hp.carries hd).regular
  obtain ⟨V, hv⟩ := hw.both.right Yᵀ
  rw [transpose_transpose] at hv
  have hu : X * q.matrix = q.matrix * V := by
    apply hw.cancel
    rw [Matrix.mul_assoc, he, Matrix.mul_assoc q.matrix V, hv, Matrix.mul_assoc q.matrix]
  rw [← Matrix.mul_assoc, ht _ _ hu, Matrix.mul_assoc, hm _ _ hv, Matrix.mul_assoc]

theorem Pass.injective (h : b.Pass R i k) (g : b.Pass R j k)
    (hd : d.Local) (hu : IsUnit R) : i = j := by
  apply Same.eq (R := R) (b := b) _ hu
  obtain ⟨es, p, hp, _, hm⟩ := h
  obtain ⟨fs, q, hq, _, ht⟩ := g
  intro Y
  obtain ⟨V, hv⟩ := (hp.carries hd).regular.both.right Yᵀ
  rw [transpose_transpose] at hv
  obtain ⟨Z, hz⟩ := (hq.carries hd).regular.both.left V
  exact ⟨Zᵀ, (hm _ _ hv).symm.trans (ht _ _ hz)⟩

variable [Finite I]

theorem Paired.perm (h : b.Paired R) (hd : d.Local) (hu : IsUnit R) :
    ∃ σ : Equiv.Perm I, ∀ i, b.Pass R i (σ i) := by
  have he (i : I) : ∃ j, b.Pass R i j := by
    rcases h i with ⟨j, hj, hj'⟩ | he
    · exact (hj (hj'.eq hu).symm).elim
    · exact he
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j hij
    exact (hf i).injective (hij.symm ▸ hf j : b.Pass R j (f i)) hd hu
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), hf⟩

theorem Paired.closed (h : b.Paired R) (hd : d.Local) (hu : IsUnit R) (i : I) :
    ∃ n : ℕ, 0 < n ∧ b.Pass (R ^ n) i i := by
  obtain ⟨σ, hs⟩ := h.perm hd hu
  have he (n : ℕ) (hn : 0 < n) : b.Pass (R ^ n) i ((σ ^ n) i) := by
    induction n, hn using Nat.le_induction with
    | base => simpa only [pow_one] using hs i
    | succ n _ ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
      exact ih.product (hs _) hd
  exact ⟨orderOf σ, orderOf_pos _, by simpa using he _ (orderOf_pos σ)⟩

theorem Paired.special [Nonempty A] (h : b.Paired R) (hd : d.Local) (hu : IsUnit R)
    (hv : UniformValue O R) (i : I) :
    ∃ (es : List E) (p : d.Open (b.state i) (b.state i)),
      d.Evaluates es p ∧ es ≠ [] ∧ UniformValue O p.matrix := by
  obtain ⟨n, hn, es, p, hp, he, ht⟩ := h.closed hd hu i
  exact ⟨_, _, hp, he, (hv.power hn).factor (hu.pow n) (b.T i) ht⟩

end Cut

/-- Fixed-assignment returns on each sector. No atom permutation,
eigenvalues of individual atom matrices or special walks are assumed. -/
def Boundaries (d : System S E X) (O : ValuationSubring ℂ) :=
  ∀ s, ∃ (I : Type) (_ : Finite I) (b : Cut d (d.V s) I) (i : I) (R : Sq (d.V s)),
    b.state i = s ∧ IsUnit R ∧ UniformValue O R ∧ b.Paired R

theorem Boundaries.special (hb : d.Boundaries O) (hd : d.Local) : d.Special O := by
  intro s
  obtain ⟨I, hi, b, i, R, he, hu, hv, hp⟩ := hb s
  have h := hp.special hd hu hv i
  rw [he] at h
  exact h

theorem integral_of_returns [Fintype S] [Fintype E] [DecidableEq S]
    (hd : d.Local) (ht : d.Tested) (hb : d.Balanced) (hr : d.Boundaries O) :
    ∃ (B : ∀ s, Sq (d.D s)) (c : E → ℂ), (∀ s, IsUnit (B s)) ∧ (∀ e, c e ≠ 0) ∧
      ∀ e, IntegralPair O ((B (d.dst e))⁻¹ * (c e • (d.word e).matrix) * B (d.src e)) :=
  integral_of_balance hd ht hb (hr.special hd)

end
end Holant.Residual.Chain.System

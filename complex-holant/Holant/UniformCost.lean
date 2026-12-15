import Holant.UniformCapacity

/-! # A cumulative bound on paths, wire dimensions and evaluation divisors -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {m n a b : ℕ}
open Compression Network Network.Faces

namespace Diagram.Expansion
variable {u : Expansion k Γ X}

structure Cost (u : Expansion k Γ X) (a b : ℕ) : Prop where
  paths : Fintype.card u.Path ≤ a ^ b
  width : ∀ i e, ((u.graph i).W e).size ≤ a
  factors : ∀ i, FactorBound a b (u.divisor i)

theorem Cost.more (h : u.Cost a m) (p : 0 < a) (l : m ≤ n) : u.Cost a n :=
  ⟨h.paths.trans (Nat.pow_le_pow_right p l),h.width,fun i => (h.factors i).more p l⟩

theorem cost_empty : (empty (k := k) (Γ := Γ) (X := X)).Cost a b :=
  ⟨by change Fintype.card Empty ≤ _; simp, fun i => Empty.elim i, fun i => Empty.elim i⟩

theorem End.cost {s : ∀ e, Layout.Sectors (D.W e).ι} (h : End k Γ D s u)
    (w : ∀ i, (D.W i).size ≤ a) : u.Cost a 0 := by
  cases h with
  | dead => exact cost_empty
  | regular =>
    exact ⟨by change Fintype.card Unit ≤ _; simp,fun _ => w,fun _ => FactorBound.one⟩

theorem join_cost {I : Type} [Fintype I] (w : I → ℕ) (f : I → Expansion k Γ X)
    (p : Fintype.card I ≤ a ^ n) (q : ∀ i, FactorBound a n (w i))
    (h : ∀ i, (f i).Cost a b) : (join w f).Cost a (b+n) := by
  refine ⟨?_,fun i => (h i.1).width i.2,fun i => ((h i.1).factors i.2).mul (q i.1)⟩
  change Fintype.card (Σ i, (f i).Path) ≤ _
  rw [Fintype.card_sigma,pow_add]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).paths)).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ p

end Diagram.Expansion

namespace UniformProgram

def visits (d n : ℕ) := (2 ^ d - 1) * n

theorem visits_zero : visits 0 n = 0 := by simp [visits]

theorem visits_succ : visits (d+1) n = visits d (2*n) + n := by
  have t : 0 < 2 ^ d := by positivity
  have u : 2 ^ (d+1) - 1 = (2^d - 1) * 2 + 1 := by rw [pow_succ]; omega
  rw [visits,u,add_mul,mul_assoc,one_mul,visits]

theorem visits_child (h : m ≤ 2*n) : visits d m ≤ visits d (2*n) := Nat.mul_le_mul_left _ h

end UniformProgram
end Holant.Tower

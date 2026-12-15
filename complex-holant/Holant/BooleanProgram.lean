import Holant.FiniteDomain

/-!
# The Boolean specialization

The atlas contains at most five ports. Its total dimension weight
is at most one. A split is impossible since a space of dimension
two is not a retract of a product of two lines.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Replica Tower

namespace Tower
variable {Γ : Menu} {k : Subfield ℂ} {ps : List Port} {ls : List LineType} {d : ℕ}

theorem size_of_weight_one (h : weight ps ≤ 1) {p : Port} (hp : p ∈ ps) : p.size ≤ 2 := by
  obtain ⟨xs,ys,rfl⟩ := List.mem_iff_append.mp hp
  rw [weight_append,weight] at h
  by_contra! e
  have t := Diagram.units_mono (show 3 ≤ p.size from e)
  rw [show Diagram.units 3 = 3 by decide] at t
  omega

theorem Fork.large {p q r : Port} (f : Fork k Γ p q r) (u : q.size < p.size)
    (v : r.size < p.size) : 2 < p.size := by
  have m : p.size ≤ q.size * r.size := by
    calc p.size = (f.R * f.J).rank := by rw [f.retract,rank_one]
         _ ≤ f.R.rank := rank_mul_le_left _ _
         _ ≤ Fintype.card (q.ι × r.ι) := rank_le_card_width _
         _ = _ := Fintype.card_prod _ _
  by_contra! a
  have b : q.size * r.size ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
  have c : 0 < q.size := Fintype.card_pos
  omega

namespace UniformProgram

def IsLeaf : {Γ : Menu} → {ps : List Port} → {ls : List LineType} → {d : ℕ} →
    UniformProgram k Γ ps ls d → Prop
  | _,_,_,_, .leaf _ _ => True
  | _,_,_,_, .split .. => False
  | _,_,_,_, @UniformProgram.measure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False

theorem leaf_zero (p : UniformProgram k Γ ps ls d) (h : d = 0) : p.IsLeaf := by
  subst d
  cases p
  exact True.intro

/-- Either terminal, or one two-dimensional measurement followed by a terminal. -/
def OneStage : {Γ : Menu} → {ps : List Port} → {ls : List LineType} → {d : ℕ} →
    UniformProgram k Γ ps ls d → Prop
  | _,_,_,_, .leaf _ _ => True
  | _,_,_,_, .split .. => False
  | _,_,_,_, @UniformProgram.measure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ batch _ _ next =>
      (∃ p, batch.measured = [p] ∧ p.size = 2) ∧ next.IsLeaf

theorem one_stage (p : UniformProgram k Γ ps ls d) (h : weight ps ≤ 1) : p.OneStage := by
  cases p with
  | leaf => exact True.intro
  | @split _ _ xs ys _ _ _ q r t _ l u f _ =>
    have a := size_of_weight_one h (p := q) (by simp)
    exact (Nat.not_lt_of_le a (f.large l u)).elim
  | measure _ _ _ _ batch bound _ next =>
    have m : batch.measured.length = 1 := by rw [batch.length]; omega
    obtain ⟨q,e⟩ := List.length_eq_one_iff.mp m
    have z : q ∈ batch.measured := e.symm ▸ List.mem_singleton_self _
    have a := size_of_weight_one h (batch.cover.mem_iff.mpr (List.mem_append_left _ z))
    have b := batch.large q z
    have t := next.depth
    exact ⟨⟨q,e,by omega⟩,next.leaf_zero (by omega)⟩

end UniformProgram
end Tower

theorem two_point_program {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (two : Fintype.card I = 2) (F : Finset (Signature I))
    (h : ¬RankObstruction (Signature.coefficients F) (Signature.initial F)) :
    ∃ (Γ : Menu) (ps : List Tower.Port) (d : ℕ)
      (p : UniformProgram (Signature.coefficients F) Γ ps [] d),
      Passage (Signature.coefficients F) (Signature.initial F) Γ ∧
      FutureAtlas (Signature.coefficients F) Γ (domainPort I) ps ∧
      ps.length ≤ 5 ∧ d ≤ 1 ∧ p.OneStage ∧
      ∀ {X E : Type} [Fintype X] [Fintype E] (H : Instance F X E), H.Uniform p := by
  obtain ⟨Γ,ps,d,p,e,a,_,b,l,q,_,_,y⟩ := ((finite_domain_holant F).2.2 h).1
  have c : chartBound (domainPort I) = 5 := by
    have u := allowance_succ 2
    rw [show Nat.choose (2 * 2) 2 = 6 by decide] at u
    change allowance (Fintype.card I) = 5
    rw [two]
    omega
  have v : depthBound (Fintype.card I) = 1 := by
    rw [two]
    norm_num [depthBound,rankCost,Finset.sum_range_succ,Diagram.units,Nat.choose]
  have z := q.trans_eq v
  exact ⟨Γ,ps,d,p,e,a,b.trans_eq c,l.trans z,p.one_stage z,y⟩

end Holant

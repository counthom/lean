import Holant.GraphCircuits

/-! # Reading any specified label assignment from the common walk representation -/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Holant.Layout.Path Analysis

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {m : Minimum k k' Γ R N x y}
    {c : Closed R N}

inductive TraceReader (m : Minimum k k' Γ R N x y) (c : Closed R N) : Type
  | dead (zero : ∃ i, IsEmpty (Active y i))
  | walks (s : Regular y) (n : ℕ) (h : (⟨k,Γ,x,m,s,c⟩ : Analysis k' R N y).Stable n)

theorem Evaluation.reader (e : Evaluation m c) : Nonempty (TraceReader m c) := by
  rcases e with ⟨z,_⟩|⟨s,n,h,_⟩
  · exact ⟨.dead z⟩
  exact ⟨.walks s n h⟩

namespace TraceReader
variable (r : TraceReader m c)

def weight (r : TraceReader m c) (w : Choice N → ℂ) : ℂ :=
  match r with
  | .dead _ => 0
  | .walks _ _ h => ∑ i : Valid c y, w (selected i.val) * formula h i

theorem weighted (w : Choice N → ℂ) :
    r.weight w = ∑ u, w u * value x u := by
  cases r with
  | dead z =>
    symm
    refine Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (m.zero c u ?_)
    obtain ⟨i,g⟩ := z
    exact fun r => g.false ⟨u i,r.2 i⟩
  | walks s n h =>
    rw [m.sum c w]
    exact Finset.sum_congr rfl fun i _ => congrArg (w (selected i.val) * ·) (formula_eq h i).symm

def entry (u : Choice N) := r.weight (fun i => if i = u then 1 else 0)

theorem exact_entry (u : Choice N) : r.entry u = value x u := by
  rw [entry,weighted]
  simp

end TraceReader
end Holant.Layout.Network

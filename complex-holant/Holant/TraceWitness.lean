import Holant.TraceReader
import Holant.FixedCircuits

/-! # Exact nonvanishing for an individual label assignment -/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Holant.Layout.Path Analysis

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {m : Minimum k k' Γ R N x y}
    {c : Closed R N}

theorem Analysis.nonzero_formula {a : Analysis k' R N y} {n : ℕ} (h : a.Stable n)
    (t : Valid a.closed y) :
    formula h t ≠ 0 ↔ ∀ z : ActiveWalks h t, walkValue h t z ≠ 0 := by
  change wordWeight h t * (∏ z : ActiveWalks h t, walkValue h t z) ≠ 0 ↔ _
  rw [mul_ne_zero_iff, and_iff_right (weight_ne h t),Finset.prod_ne_zero_iff]
  simp

theorem Valid.admissible (t : Valid c y) : c.Admissible y (selected t.val) :=
  ⟨t.property,fun i => (t.val i).property⟩

namespace TraceReader
variable (r : TraceReader m c)

def Accepts (r : TraceReader m c) (u : Choice N) : Prop :=
  match r with
  | .dead _ => False
  | .walks _ _ h => ∃ t : Valid c y, selected t.val = u ∧
      ∀ z : ActiveWalks h t, walkValue h t z ≠ 0

theorem accepts_iff (u : Choice N) : r.Accepts u ↔ value x u ≠ 0 := by
  cases r with
  | dead z =>
    obtain ⟨i,f⟩ := z
    have e := m.zero c u (fun a => f.false ⟨u i,a.2 i⟩)
    simp [Accepts,e]
  | walks s n h =>
    constructor
    · rintro ⟨t,rfl,b⟩
      rw [← m.value c,formula_eq h t]
      exact (nonzero_formula h t).mpr b
    intro b
    have a : c.Admissible y u := by by_contra v; exact b (m.zero c u v)
    let t : Valid c y := ⟨fun i => ⟨u i,a.2 i⟩,a.1⟩
    refine ⟨t,rfl,(nonzero_formula h t).mp ?_⟩
    rw [← formula_eq, m.value c]
    exact b

theorem units {u : Choice N} (a : r.Accepts u) : c.Match u ∧ FixedUnits x u := by
  cases r with
  | dead => exact False.elim a
  | walks s n h =>
    obtain ⟨t,rfl,_⟩ := a
    exact ⟨t.property,Frozen.invertible m s t.admissible⟩

end TraceReader
end Holant.Layout.Network

import Holant.GraphFactors
import Holant.FullPairing

/-!
# Weighted contraction of a closed family with full returns

One minimum and one collection of two-sector matrices work for every
weight on the label assignments. The weights may couple vertices.
-/

noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

abbrev Valid (c : Closed R N) (y : Data R N) := {t : LiveChoice y // c.Match (selected t)}

theorem Minimum.sum (h : Minimum k k' Γ R N x y) (c : Closed R N) (w : Choice N → ℂ) :
    ∑ t, w t * Network.value x t =
      ∑ t : Valid c y, w (selected t.val) * numerical y (selected t.val) := by
  symm
  refine Fintype.sum_of_injective (fun t : Valid c y => selected t.val) ?_ _ _ ?_ ?_
  · intro a b eq
    exact Subtype.ext (funext fun i => Subtype.ext (congrFun eq i))
  · intro t ht
    refine mul_eq_zero_of_right _ (h.zero c t ?_)
    rintro ⟨e,u⟩
    exact ht ⟨⟨fun i => ⟨t i,u i⟩,e⟩,rfl⟩
  · intro t
    rw [h.value c]

theorem Family.evaluation [IsAlgClosed k] [ConjField k] (h : Family k Γ R N x)
    (hg : Γ.over k) (hq : NoQ k Γ) (f : FullCuts x) (c : Closed R N) :
    ∃ (y : Data R N) (d : Factors y), Minimum k ⊤ Γ R N x y ∧ Supported y ∧
      (∀ t, ¬ c.Admissible y t → value x t = 0) ∧
      (∀ t : LiveChoice y, value x (selected t) = d.scalar t * d.sum t c) ∧
      ∀ w : Choice N → ℂ, ∑ t, w t * value x t =
        ∑ t : Valid c y, w (selected t.val) * (d.scalar t.val * d.sum t.val c) := by
  obtain ⟨y,m,s,p⟩ := h.full_pairing hg hq f
  refine ⟨y,p.factors,m,s,m.zero c,fun t => (m.value c _).symm.trans
    (p.factors.evaluation t c),fun w => ?_⟩
  rw [m.sum c w]
  exact Finset.sum_congr rfl fun t _ => congrArg (_ * ·) (p.factors.evaluation t.val c)

end Holant.Layout.Network

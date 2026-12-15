import Holant.FixedInvertible
import Holant.GraphCircuits

/-!
# Shared walks and invertible drawings for each admissible assignment

The fixed-word drawing uses only the tables from the selected assignment.
This specialization is made after obtaining one minimum for the family.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {t : Choice N} {c : Closed R N}

def FixedUnits (x : Data R N) (t : Choice N) :=
  ∀ i j, Frozen.HasUnit (Frozen.select t x) i j ((N i).sector (t i) j)

theorem Minimum.fixed_units (h : Minimum k k' Γ R N x y) (f : OrdinaryCuts x)
    (a : c.Admissible y t) : FixedUnits x t :=
  Frozen.invertible h (h.regular f (fun i => ⟨t i,a.2 i⟩)) a

theorem Family.walks_and_returns [IsAlgClosed k] [ConjField k] (g : Family k Γ R N x)
    (hg : Γ.over k) (hq : NoQ k Γ) (f : OrdinaryCuts x) (c : Closed R N) :
    ∃ (y : Data R N) (m : Minimum k ⊤ Γ R N x y), Evaluation m c ∧
      ∀ t, c.Admissible y t → FixedUnits x t := by
  obtain ⟨y,m,r⟩ := g.ordinary hg hq f c
  exact ⟨y,m,r,fun _ l => m.fixed_units f l⟩

theorem Family.nonzero_returns [IsAlgClosed k] [ConjField k] (g : Family k Γ R N x)
    (hg : Γ.over k) (hq : NoQ k Γ) (f : OrdinaryCuts x) (c : Closed R N)
    (n : value x t ≠ 0) : c.Match t ∧ FixedUnits x t := by
  obtain ⟨y,m⟩ := g.minimum hg hq ⊤
  have a : c.Admissible y t := by by_contra l; exact n (m.zero c t l)
  exact ⟨a.1,m.fixed_units f a⟩

end Holant.Layout.Network

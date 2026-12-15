import Holant.FixedBalance
import Holant.ReturnCriterion

/-!
# Full returns with labels fixed on all lifts

Admissibility at the common minimum suffices. There is no assumption
that the closed contraction of the selected words is nonzero.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {t : Choice N} {c : Closed R N}

namespace Frozen

theorem select_limit (t : Choice N) (l : InOrbit (Vertex.wire (vertices R N)) x y) :
    InOrbit (Vertex.wire (vertices R (pin t))) (select t x) (select t y) := by
  refine zClosure_map (F := select t) (c := cells) (d := cells) ?_ l ?_
  · exact fun z => PolyFn.var (cells (U := Vertex.Space (vertices R N))) ⟨⟨z.1.1,t z.1.1⟩,z.2⟩
  rintro _ ⟨g,rfl⟩
  exact mem_zClosure ⟨g,rfl⟩

end Frozen
end Holant.Layout.Network

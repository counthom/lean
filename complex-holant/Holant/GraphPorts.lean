import Holant.AssignSites
import Holant.SplitFactors

/-!
# Signed local slots and the three systems of wire names
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Tower

instance portNonempty (p : Tower.Port) : Nonempty p.ι := p.wire.nonempty

structure Edge where
  port : Tower.Port
  sectors : Sectors port.ι

variable {E X : Type} (R : E → Edge)

/-- The labels at one vertex can include information other than the
sector indices. The same sector tuple may occur many times. -/
structure Node (R : E → Edge) where
  label : Tower.Port
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  edge : I → E
  sign : I → Bool
  sector : label.ι → ∀ i, (R (edge i)).sectors.I

attribute [instance] Node.fi Node.di

namespace Network
variable (N : X → Node R)

abbrev carrier : E ⊕ X → Tower.Port :=
  Sum.elim (fun e => (R e).port) (fun x => (N x).label)
abbrev domain (z : E ⊕ X) := (carrier R N z).ι
abbrev Piece := Σ e, (R e).sectors.I
abbrev localType (i : Piece R) := (R i.1).sectors.V i.2

variable [Fintype E] [Fintype X]

abbrev large (e : E) : Bundle (R e).port.ι := fresh (domain R N) (.inl e)
abbrev alphabet (x : X) : Bundle (N x).label.ι := fresh (domain R N) (.inr x)
abbrev small (e : E) (i : (R e).sectors.I) : Bundle ((R e).sectors.V i) :=
  fresh (localType R) ⟨e,i⟩

theorem tag_map :
    ∃ p : TagMap, (∀ e, p.lower (large R N e) = (R e).port.wire) ∧
      ∀ x, p.lower (alphabet R N x) = (N x).label.wire := by
  obtain ⟨p,h⟩ := assign_bundles (W := domain R N) (fun i => (carrier R N i).wire)
  exact ⟨p,fun e => h (.inl e),fun x => h (.inr x)⟩

def FitsEdges (g : Change) :=
  ∀ e, AlignedCuts (large R N e) (R e).sectors.c (R e).sectors.E g

theorem tests (M : ArrayM) : ∃ T : ArrayM, ∀ e i,
    localSum T (small R e i) = restrictGate ((R e).sectors.E i) (localSum M (large R N e)) := by
  obtain ⟨T,h⟩ := assign_test (W := localType R) (fun z =>
    restrictGate ((R z.1).sectors.E z.2) (localSum M (large R N z.1)))
  exact ⟨T,fun e i => h ⟨e,i⟩⟩

theorem rotate (g : Change) :
    ∃ f : Change, FitsEdges R N f ∧ (∀ x, f.matrix (alphabet R N x) = 1) ∧
      ∀ e i b, f.matrix ((large R N e).side b) * (R e).sectors.target i b *
        g.matrix ((small R e i).side b) = (R e).sectors.source i b := by
  let U := fun e i => g.matrix (small R e i)
  let W := fun e i => (g.matrix (small R e i).dual)ᵀ
  have he (e : E) (i) : U e i * W e i = 1 := mul_eq_one_comm.mp (g.cancel _)
  let A : ∀ i, Sq (domain R N i) := fun i =>
    match i with
    | .inl e => (R e).sectors.restore (W e)
    | .inr _ => 1
  let B : ∀ i, Sq (domain R N i) := fun i =>
    match i with
    | .inl e => (R e).sectors.reset (U e)
    | .inr _ => 1
  have h (i) : B i * A i = 1 := by
    cases i with
    | inl e => exact (R e).sectors.undo _ _ (he e)
    | inr x => exact Matrix.one_mul _
  obtain ⟨f,p,n⟩ := assign_matrices (W := domain R N) A B h
  refine ⟨f,fun e => ?_,fun x => p (.inr x),fun e i b => ?_⟩
  · exact (R e).sectors.aligns (he e) (p (.inl e)) (n (.inl e))
  exact (R e).sectors.convert_slot (B := small R e) (p (.inl e)) (n (.inl e)) i b

end Network
end Holant.Layout

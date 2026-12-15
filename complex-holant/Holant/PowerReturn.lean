import Holant.PowerNetwork

/-! # The grouped matching supplies all ordinary cuts of the line resolution -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Refinement
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I U X : Type} [Fintype M] [Fintype U] [Fintype X] {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)
    {Q : U → Port} {S : U → Edge} {G : X → Ports (M ⊕ U)}
open Tied.Grouped
variable (n : LabelsFor k Γ (before g t S) G) (p : lineCover g t S G)

omit [Fintype X] [Fintype M] [Fintype U] in
theorem cases_after (S : U → Edge) (e : M ⊕ (J ⊕ J) × U) :
    (∀ s, Fintype.card ((after g t S e).sectors.V s) = 1) ∨
      Tied.Grouped.retained e ∧ ∀ u b, ∃ s, Nonempty (Reader (blocks g t S e s) u b) := by
  cases e with
  | inl i =>
    exact .inl (fun _ => Fintype.card_fin 1)
  | inr j => exact .inr ⟨trivial,fun u b => ⟨u,⟨same (S j.2) u b⟩⟩⟩

abbrev merged (u : Data (after g t S) p.node) :=
  Refinement.merge (N := Tied.Grouped.nodes (J ⊕ J) n.node) (blocks g t S) p u

theorem support_cuts {x : Data (before g t S) n.node} {u : Data (after g t S) p.node}
    (h : RetainedCuts x) (eq : merged g t n p u = stack (J ⊕ J) x) :
    OrdinaryCuts u := by
  have b : RetainedCuts (merged g t n p u) := eq.symm ▸ Tied.Grouped.full _ h
  intro i j
  rcases cases_after g t S ((p.node i).edge j) with l | ⟨a,f⟩
  · exact .inr l
  left
  intro u
  obtain ⟨s,⟨q⟩⟩ := f u ((p.node i).sign j)
  exact Refinement.returns (N := Tied.Grouped.nodes (J ⊕ J) n.node) (blocks g t S) p q
    (b i j a s)

end Holant.Layout.Network.Faces

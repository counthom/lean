import Holant.ReadSingle

/-!
# A single triangle for an exposed word

No positivity assumption on unrelated slices is needed beyond positive
semidefiniteness. They can vanish and their marginal ranks can differ.
A word supplying an invertible block is required for every sector of
the control test, with no bound on how many other words are present.
-/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace Holant.Replica.SliceMap
open Classical Residual

variable {A B D Z S : Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {b : Bundle B} {d : Bundle D} {z : Bundle Z}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D]
  [Fintype Z] [DecidableEq Z] {V : S → Type}
  [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)] [∀ s, Nonempty (V s)]
  {R : Z → Sq (A × B)} {E : ∀ s, Matrix D (V s) ℂ}

theorem single (h : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) R)
    (s : StableCones k Γ) (e : Alphabet k Γ z) (u : ∀ t, (R t).PosSemidef)
    (test : SquareTest k Γ a.dual)
    (w : MarginalRead k Γ a d) (f : ∀ r, Frame (E r)) (q : ControlTest k Γ d E)
    (cover : ∀ r, ∃ t, IsUnit (restrictGate (E r) (w.map (partialLeft (R t)))))
    {r : S} {t : Z} (v : w.Faithful (E r) (partialLeft (R t))) :
    SingleBlock (R t) := by
  let c : ∀ t, TransferChart (R t) := fun t => Classical.choice
    (TransferChart.exists_chart (u t))
  have g := copies_of_alphabet e
  have hh := fun i => (u i).isHermitian
  apply TransferChart.single_at c s e h hh test t
  exact w.unique (P := fun i => (c i).central) (M := fun i => partialLeft (R i))
    (fun i => (c i).central_pieces) (fun i => (c i).central_support (hh i)) g
    (TransferChart.central_cone c s g h) (TransferChart.partial_cone s g h hh) f q cover v

theorem ordinary {E : ∀ s, Matrix A (V s) ℂ}
    (h : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) R)
    (s : StableCones k Γ) (e : Alphabet k Γ z) (u : ∀ t, (R t).PosSemidef)
    (test : SquareTest k Γ a.dual)
    (f : ∀ r, Frame (E r)) (q : ControlTest k Γ a E)
    (cover : ∀ r, ∃ t, IsUnit (restrictGate (E r) (partialLeft (R t))))
    {r : S} {t : Z} {N : Sq (V r)}
    (v : partialLeft (R t) = extendBy (E r) N) (hn : IsUnit N) :
    SingleBlock (R t) := by
  apply h.single s e u test (.direct k Γ a) f q cover (r := r)
  rw [v]
  exact MarginalRead.faithful_direct (f r) hn

end Holant.Replica.SliceMap

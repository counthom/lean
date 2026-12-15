import Holant.MixedSupport

/-! # The mixed support graph starts from ordinary returns and any old lines -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)

variable {U X : Type} [Fintype M] [Fintype U] [Fintype X] {S : U → Edge} 
    {G : X → Ports (M ⊕ U)} {x : State (oldInput q t (physicalTypes S)) G}
    {u : State (newInput g t (physicalTypes S)) (Sheets.portList (J ⊕ J) G)}
    (n : LabelsFor k Γ (before g t S) G) (p : lineCover g t S G)
open Tied.Grouped

section
variable {E Y : Type} [Fintype E] [Fintype Y] {W V : E → Port} {H : Y → Ports E}

theorem trivial_ops {L : Ops V W} (x : State W H)
    (u : ∀ e, (⟨V e,L e⟩ : Σ p : Port, Bool → Matrix p.ι (W e).ι ℂ) =
      ⟨W e,fun _ => 1⟩) :
    (⟨V,push L x⟩ : Σ p : E → Port, State p H) = ⟨W,x⟩ := by
  have e : V = W := funext fun i => congrArg Sigma.fst (u i)
  subst V
  have r : L = (fun _ _ => 1) := funext fun i => eq_of_heq (Sigma.mk.inj (u i)).2
  rw [r,push_id]

end

abbrev original (x : State (oldInput q t (physicalTypes S)) G) :=
  sourceData g t (identityOps S) n x

def SafeInput (x : State (oldInput q t (physicalTypes S)) G) :=
  ∀ i j, Tied.Grouped.retained ((G i).edge j) →
    Returns x i j () ∨ ∀ s, Fintype.card (((before g t S) ((G i).edge j)).sectors.V s) = 1

theorem original_id (x : State (oldInput q t (physicalTypes S)) G) :
    (⟨physicalTypes (before g t S),push (oldOps g t (identityOps S)) x⟩ :
      Σ w : M ⊕ U → Port, State w G) = ⟨oldInput q t (physicalTypes S),x⟩ := by
  apply trivial_ops
  rintro (i|i) <;> rfl

theorem mixed_input (h : SafeInput g t x) : RetainedOrdinary (original g t n x) := by
  intro i j e
  rcases h i j e with f|l
  · left
    intro s
    apply returns_after_sum
    rw [original,n.restore]
    let r (z : Σ w : M ⊕ U → Port, State w G) := Returns z.2 i j ()
    exact (congrArg r (original_id g t x)).mpr f
  exact Or.inr l

theorem aligned_mixed (c : Compression.Closed G) (a : MixedCopies g t x u)
    (h : SafeInput g t x) (v : ∀ i, ResidualData k Γ (S i).port.wire (S i).sectors) :
    OrdinaryCuts (alignedData g t (identityOps S) p u) := by
  obtain ⟨l⟩ := before_labels g t (identity_usable v) G
  exact mixed_support g t (identityOps S) l p c a (mixed_input g t l h)

end Holant.Layout.Network.Faces

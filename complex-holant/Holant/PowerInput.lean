import Holant.PowerCuts

/-! # The unaltered input with already prepared retained sectors -/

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
variable (D : Ops (physicalTypes S) Q)

abbrev identityOps (S : U → Edge) : Ops (physicalTypes S) (physicalTypes S) :=
  fun i _ => (1 : Sq (S i).port.ι)

theorem live_one {T : Type} [e : DecidableEq T] {a : Bundle T} (l : Live Γ a) :
    ConeMap k Γ a a (1 : Sq T) := by
  cases Subsingleton.elim e (Classical.typeDecidableEq T)
  exact coneMap_of_has (l.wires (k := k))

omit [Fintype U] in
theorem identity_usable (a : ∀ i, ResidualData k Γ (S i).port.wire (S i).sectors) :
    Usable k Γ (identityOps S) := by
  refine ⟨a,?_⟩
  intro i s
  obtain ⟨_,_,u⟩ := (a i).shown
  have l := (live_draw u).right.left
  cases s
  · change ConeMap k Γ (S i).port.wire.dual (S i).port.wire.dual (1 : Sq (S i).port.ι)
    exact live_one l.dual
  change ConeMap k Γ (S i).port.wire (S i).port.wire (1 : Sq (S i).port.ι)
  exact live_one l

section
variable {E : Type} [Fintype E] {W V : E → Port} {F : X → Ports E}

theorem unchanged {L : Ops V W} {x : State W F} (h : FullCuts x)
    (u : ∀ e, (⟨V e,L e⟩ : Σ p : Port, Bool → Matrix p.ι (W e).ι ℂ) =
      ⟨W e,fun _ => 1⟩) : FullCuts (push L x) := by
  have e : V = W := funext fun i => congrArg Sigma.fst (u i)
  subst V
  have r : L = (fun _ _ => 1) := by
    funext i
    exact eq_of_heq (Sigma.mk.inj (u i)).2
  rw [r,push_id]
  exact h

end

theorem identity_full {x : State (oldInput q t (physicalTypes S)) G} (h : FullCuts x) :
    FullCuts (push (oldOps g t (identityOps S)) x) := by
  apply unchanged h
  rintro (i|i) <;> rfl

end Holant.Layout.Network.Faces

import Holant.BatchLayer

/-! # Renumbering the edges of a signed diagram -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}
open Measurement.Closing Measurement.Device
variable {T Y : Type}
variable {F : Type} [Fintype F] (e : E ≃ F) {U : F → Tower.Port}

def reindex (e : E ≃ F) (G : X → Ports E) (i : X) : Ports F where
  I := (G i).I
  edge j := e ((G i).edge j)
  sign := (G i).sign

omit [Fintype E] [Fintype F] [Fintype X] in
theorem Closed.reindex (c : Closed G) : Closed (reindex e G) :=
  ((e.prodCongr (Equiv.refl Bool)).bijective.comp c)

def renameState (h : W = U ∘ e) (x : State W G) : State U (reindex e G) :=
  let z : State (U ∘ e) G := cast (congrArg (fun V => State V G) h) x
  pack U (reindex e G) (fun i r => tensor (W := U ∘ e) (G := G) z i r)

theorem Available.renameState (h : W = U ∘ e) (a : Available k Γ x) :
    Available k Γ (renameState (W := W) (G := G) (U := U) e h x) := by
  subst W
  intro i
  rw [Compression.renameState,tensor_pack]
  exact a i

theorem rename_value (h : W = U ∘ e) (x : State W G) :
    closedValue (renameState (W := W) (G := G) (U := U) e h x) = closedValue x := by
  subst W
  rw [closedValue,renameState,tensor_pack,closedValue,Network.contraction,Network.contraction]
  symm
  refine Fintype.sum_equiv (Equiv.piCongrLeft (physical U) e) _ _ fun t => ?_
  refine Finset.prod_congr rfl fun i _ => congrArg (tensor x i) ?_
  funext j
  exact (Equiv.piCongrLeft_apply_apply _ e t ((G i).edge j)).symm

end Holant.Layout.Compression

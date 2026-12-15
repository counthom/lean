import Holant.SitePacking
import Holant.GraphMeasure

/-!
# Keeping one grouped edge and separate unmeasured strands

The edge set changes from M ⊕ U to M ⊕ (K × U). Each occurrence
of an edge in M retains one slot. Each other slot is replicated once
for each element of K. No part of the proof excludes self-loops.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression.Sheets
open Classical Replica Residual Network Tower Measurement Measurement.Closing Measurement.Device

variable {M U X T Y : Type} [Fintype M] [Fintype U] [Fintype X]
    {p : Port} {q : U → Port} {G : X → Ports (M ⊕ U)}
    {k : Subfield ℂ} {Γ : Menu} {ps : List Port}
open Fusion
variable {K : Type} [Fintype K] [DecidableEq K]

def CopiesAt (K : Type) : M ⊕ U → Type
  | .inl _ => Unit
  | .inr _ => K

instance (e : M ⊕ U) : Fintype (CopiesAt K e) := by
  cases e
  · exact inferInstanceAs (Fintype Unit)
  exact inferInstanceAs (Fintype K)

instance (e : M ⊕ U) : DecidableEq (CopiesAt K e) := by
  cases e
  · exact inferInstanceAs (DecidableEq Unit)
  exact inferInstanceAs (DecidableEq K)

def edge : (e : M ⊕ U) → CopiesAt K e → M ⊕ K × U
  | .inl i,_ => .inl i
  | .inr i,t => .inr (t,i)

def portList (K : Type) [Fintype K] [DecidableEq K] (G : X → Ports (M ⊕ U)) (x : X) :
    Ports (M ⊕ K × U) where
  I := Σ j : (G x).I, CopiesAt K ((G x).edge j)
  edge j := edge ((G x).edge j.1) j.2
  sign j := (G x).sign j.1

def address (K : Type) [Fintype K] [DecidableEq K] (G : X → Ports (M ⊕ U)) :
    Addr (portList K G) ≃ Σ i : Addr G, CopiesAt K (atEdge G i).1 where
  toFun x := ⟨⟨x.1,x.2.1⟩,x.2.2⟩
  invFun x := ⟨x.1.1,x.1.2,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rearrange (K M U : Type) :
    (Σ i : (M ⊕ U) × Bool, CopiesAt K i.1) ≃ (M ⊕ K × U) × Bool where
  toFun x := (edge x.1.1 x.2,x.1.2)
  invFun
    | (.inl i,b) => ⟨(.inl i,b),()⟩
    | (.inr (t,i),b) => ⟨(.inr i,b),t⟩
  left_inv := by
    rintro ⟨⟨i|i,b⟩,t⟩
    · cases t; rfl
    rfl
  right_inv := by rintro ⟨i|⟨t,i⟩,b⟩ <;> rfl

omit [Fintype M] [Fintype U] [Fintype X] in
theorem closed (K : Type) [Fintype K] [DecidableEq K] (c : Closed G) : Closed (portList K G) :=
  (((address K G).trans (Equiv.sigmaCongrLeft
    (β := fun i : (M ⊕ U) × Bool => CopiesAt K i.1) (Equiv.ofBijective _ c))).trans
      (rearrange K M U)).bijective

omit [Fintype M] [Fintype U] [Fintype X] in
theorem arity [Nonempty K] (G : X → Ports (M ⊕ U)) (x : X) :
    Fintype.card (portList K G x).I ≤ Fintype.card K * Fintype.card (G x).I := by
  have g (e : M ⊕ U) : Fintype.card (CopiesAt K e) ≤ Fintype.card K := by
    cases e with
    | inl i =>
      change Fintype.card Unit ≤ _
      rw [Fintype.card_unit]
      exact Fintype.card_pos
    | inr i => exact le_rfl
  change Fintype.card (Σ j : (G x).I, CopiesAt K ((G x).edge j)) ≤ _
  rw [Fintype.card_sigma]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ => g ((G x).edge j))).trans
  simp [mul_comm]

end Holant.Layout.Compression.Sheets

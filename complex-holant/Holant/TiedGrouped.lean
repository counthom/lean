import Holant.TiedBundles

/-! # Tied rows with one grouped slot per measured incidence -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied.Grouped
open Classical Replica Residual Network Tower Compression Compression.Sheets
variable {K M U X : Type} [Fintype K] [DecidableEq K] [Fintype M] [Fintype U]
    [Fintype X] {R : M ⊕ U → Edge} {N : X → Node R} {x : Data R N}

abbrev wires (K : Type) [Fintype K] [DecidableEq K] (R : M ⊕ U → Edge) :
    M ⊕ K × U → Edge := Sum.elim (fun i => power K (R (.inl i)))
      (fun a => R (.inr a.2))

def pick (R : M ⊕ U → Edge) (e : M ⊕ U) (t : CopiesAt K e) :
    (R e).sectors.I ≃ (wires K R (Sheets.edge e t)).sectors.I := by
  cases e <;> exact Equiv.refl _

abbrev space (R : M ⊕ U → Edge) (e : M ⊕ U) (b : (R e).sectors.I) (t : CopiesAt K e) :=
  (wires K R (Sheets.edge e t)).sectors.V (pick R e t b)

def split (K : Type) [Fintype K] [DecidableEq K] (R : M ⊕ U → Edge) :
    (e : M ⊕ U) → (b : (R e).sectors.I) →
      (K → (R e).sectors.V b) ≃ (∀ t : CopiesAt K e, space R e b t)
  | .inl _,_ => ⟨fun f _ => f,fun g => g (),fun _ => rfl,fun _ => funext (fun t => by cases t; rfl)⟩
  | .inr _,_ => Equiv.refl _

def shapeAt (K : Type) [Fintype K] [DecidableEq K] (R : M ⊕ U → Edge) :
    (e : M ⊕ U) → (b : (R e).sectors.I) → Image K ((R e).sectors.V b)
  | .inl i,b => Image.group (small (wires K R) (.inl i) b)
  | .inr i,b => Image.separate (fun k => small (wires K R) (.inr (k,i)) b)

def Tags (R : M ⊕ U → Edge) (r : Scheme K) :=
  ∀ z, r (namedSite (localType R) z) = shapeAt K R z.1 z.2

theorem tags (K : Type) [Fintype K] [DecidableEq K] (R : M ⊕ U → Edge) :
    ∃ r : Scheme K, Tags R r :=
  assign_images (W := localType R) (fun z => shapeAt K R z.1 z.2)

abbrev nodes (K : Type) [Fintype K] [DecidableEq K] (N : X → Node R) (i : X) :
    Node (wires K R) where
  label := (N i).label
  I := (portList K (layout N) i).I
  edge := (portList K (layout N) i).edge
  sign := (portList K (layout N) i).sign
  sector t j := pick R ((N i).edge j.1) j.2 ((N i).sector t j.1)

end Holant.Layout.Tied.Grouped

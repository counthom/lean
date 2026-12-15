import Holant.MixedInput

/-! # Dummy wires for mixed device types, with the canonical identification -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces.Pairs
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Measurement.Closing Residual.Scaling.Words
variable {M U X I : Type} [Fintype M] [Fintype U] [Fintype X] {Γ : Menu} {k : Subfield ℂ}
    {q : I → Port} {t : M → I} {Q : U → Port} {G : X → Ports (M ⊕ U)}
    {σ : Equiv.Perm M} (ht : ∀ i, t (σ i) = t i)
open Fusion

abbrev input (q : I → Port) (t : M → I) (Q : U → Port) := oldInput q t Q
abbrev output (q : I → Port) (t : M → I) (Q : U → Port) := ports (doubled (portAt q t)) Q
abbrev Values (q : I → Port) (t : M → I) (Q : U → Port) := Ends (output q t Q)

def omitExtra (z : Values q t Q) : Ends (input q t Q)
  | (.inl i,b) => (z (.inl i,b)).1
  | (.inr i,b) => z (.inr i,b)

def wire (i : M) (b : Bool) (z : Values q t Q) : (q (t i)).ι := (z (.inl i,b)).2

def extra (i : M) (b : Bool) :=
  marks ((q (t i)).wire.side (!b)) (wire (q := q) (t := t) (Q := Q) i b)

def linkMarks (q : I → Port) (Q : U → Port) (t : M → I) (σ : Equiv.Perm M) (i : M) :=
  extra (q := q) (Q := Q) (t := t) i false + extra (q := q) (Q := Q) (t := t) (σ i) true

def link (i : M) (z : Values q t Q) : ℂ :=
  delta (straight (ambient q t) σ (sizes σ (Device.physical q) t ht) i (wire (σ i) true z))
    (wire i false z)

omit [Fintype M] [Fintype U] in
theorem realize {T : Type} {a b : I} (e : a = b) (x : T → (q a).ι) (y : T → (q b).ι)
    (h : Has k Γ (q b).wire 1) :
    Realized k Γ (marks (q b).wire y + marks (q a).wire.dual x)
      (fun z => delta ((Fintype.equivFin (q b).ι).symm
        (Fin.cast (congrArg (count (Device.physical q)) e) (Fintype.equivFin _ (x z)))) (y z)) := by
  subst a
  refine ⟨_,ends (q b).wire,_,fun z => (y z,x z),actual h,rfl,?_⟩
  intro z
  simp [Matrix.one_apply,delta,eq_comm]

omit [Fintype M] [Fintype U] in
theorem realized (h : ∀ i, Has k Γ (q (t i)).wire 1) (i : M) :
    Realized k Γ (linkMarks q Q t σ i) (link ht i) :=
  realize (q := q) (ht i) (wire (σ i) true) (wire i false) (h i)

omit [Fintype M] [Fintype U] in
theorem added (q : I → Port) (Q : U → Port) (t : M → I) (i : M) (b : Bool) :
    edgeMarks (id : Values q t Q → _) (.inl i,b) =
      edgeMarks (omitExtra (q := q) (Q := Q) (t := t)) (.inl i,b) +
        extra (q := q) (Q := Q) (t := t) i b := by
  change marks ((ends (q (t i)).wire).side b) (fun z : Values q t Q => z (.inl i,b)) = _
  rw [ends,Bundle.side_pair,Bundle.side_dual]
  rfl

end Holant.Layout.Network.Faces.Pairs

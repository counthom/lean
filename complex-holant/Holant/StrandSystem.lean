import Holant.StrandRows

/-!
# Replacing one edge by its strands

A sector of the original edge is the product of the corresponding
sectors on all strands. A nontrivial choice of sector has to be
recorded on at least two strands.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual Reversed Tower Network

variable {E X : Type} {W : E → Port}

structure Decomposition (A : Type) [Fintype A] [DecidableEq A] {S : Type} [Fintype S]
    (V : S → Type) [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)] where
  P : S → Sq A
  cuts : Cuts A V
  laws : CutBasis P cuts
  total : ∑ i, P i = 1

abbrev Decomposition.sectors {A : Type} [Fintype A] [DecidableEq A]
    {S : Type} [Fintype S] [Nonempty S] {V : S → Type}
    [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)] [∀ s, Nonempty (V s)]
    (a : Decomposition A V) : Sectors A :=
  ⟨S,V,a.P,a.cuts,a.laws,a.total⟩

structure Factors where
  K : Type
  [fk : Fintype K]
  [dk : DecidableEq K]
  [nk : Nonempty K]
  S : Type
  [fs : Fintype S]
  [ns : Nonempty S]
  part : K → Port
  V : K → S → Type
  [fv : ∀ j s, Fintype (V j s)]
  [dv : ∀ j s, DecidableEq (V j s)]
  [nv : ∀ j s, Nonempty (V j s)]
  localCuts : ∀ j, Decomposition (part j).ι (V j)
  repeated : Subsingleton S ∨ Nontrivial K

attribute [instance] Factors.fk Factors.dk Factors.nk Factors.fs Factors.ns
  Factors.fv Factors.dv Factors.nv

structure System (p : Port) extends Factors where
  whole : Decomposition p.ι (fun s => ∀ j, V j s)

variable (d : ∀ e, System (W e))

abbrev old (e : E) : Edge := ⟨W e,(d e).whole.sectors⟩
abbrev SplitEdges := Σ e, (d e).K
abbrev pieces (a : SplitEdges d) : Edge :=
  ⟨(d a.1).part a.2,((d a.1).localCuts a.2).sectors⟩

variable (N : X → Node (old d))

abbrev split (i : X) : Node (pieces d) where
  label := (N i).label
  I := Σ j, (d ((N i).edge j)).K
  edge a := ⟨(N i).edge a.1,a.2⟩
  sign a := (N i).sign a.1
  sector t a := (N i).sector t a.1

abbrev spaces (i : X) (t : (N i).label.ι) (j : (N i).I) (l : (d ((N i).edge j)).K) :=
  (d ((N i).edge j)).V l ((N i).sector t j)

abbrev joinSlots (i : X) (t : (N i).label.ι) :
    (∀ a, letter (pieces d) (split d N) i t a) ≃ (∀ j, letter (old d) N i t j) :=
  collect (spaces d N i t)

variable [Fintype E] [Fintype X]

abbrev Before := Data (old d) N
abbrev After := Data (pieces d) (split d N)

def ungroup (x : Before d N) : After d N :=
  fun z a => row (old d) N x z.1 z.2
    (joinSlots d N z.1 z.2 ((piece (pieces d) (split d N) z.1 z.2).place.symm a))

def regroup (y : After d N) : Before d N :=
  fun z a => row (pieces d) (split d N) y z.1 z.2
    ((joinSlots d N z.1 z.2).symm ((piece (old d) N z.1 z.2).place.symm a))

theorem ungroup_row (x : Before d N) (i : X) (t : (N i).label.ι) :
    row (pieces d) (split d N) (ungroup d N x) i t =
      row (old d) N x i t ∘ joinSlots d N i t := by
  funext a
  exact congrArg (row (old d) N x i t ∘ joinSlots d N i t)
    ((piece (pieces d) (split d N) i t).place.symm_apply_apply a)

theorem regroup_row (y : After d N) (i : X) (t : (N i).label.ι) :
    row (old d) N (regroup d N y) i t =
      row (pieces d) (split d N) y i t ∘ (joinSlots d N i t).symm := by
  funext a
  exact congrArg (row (pieces d) (split d N) y i t ∘ (joinSlots d N i t).symm)
    ((piece (old d) N i t).place.symm_apply_apply a)

end Holant.Layout.Strand

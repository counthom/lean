import Holant.GraphSynthesis

/-!
# Grouping vertices and locating signed incidences

A batch groups vertices without contracting any of their edges.
In particular an edge whose ends land together survives as a loop.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}
open Measurement.Closing Measurement.Device
variable {T Y : Type}
variable [Fintype Y] [DecidableEq Y]

def collectPorts (G : X → Ports E) (a : X → Y) (y : Y) : Ports E where
  I := Σ i : {i // a i = y}, (G i.val).I
  edge j := (G j.1.val).edge j.2
  sign j := (G j.1.val).sign j.2

omit [Fintype E] [Fintype Y] in
def ungroupAddr (G : X → Ports E) (a : X → Y) : Addr (collectPorts G a) ≃ Addr G where
  toFun p := ⟨p.2.1.val,p.2.2⟩
  invFun p := ⟨a p.1,⟨p.1,rfl⟩,p.2⟩
  left_inv := by rintro ⟨y,⟨i,rfl⟩,j⟩; rfl
  right_inv := by intro; rfl

omit [Fintype E] [Fintype Y] in
theorem Closed.collect (c : Closed G) (a : X → Y) : Closed (collectPorts G a) :=
  c.comp (ungroupAddr G a).bijective

def owner (c : Closed G) (z : E × Bool) : X :=
  ((Equiv.ofBijective (atEdge G) c).symm z).1

omit [Fintype E] [Fintype X] in
theorem owner_at (c : Closed G) (p : Addr G) : owner c (atEdge G p) = p.1 :=
  congrArg Sigma.fst ((Equiv.ofBijective _ c).symm_apply_apply p)

def edgeMarks (w : T → Ends W) (z : E × Bool) :=
  marks ((W z.1).wire.side z.2) (fun t => w t z)

omit [Fintype Y] in
theorem fiber_sum {B : Type*} [AddCommMonoid B] (a : X → Y) (y : Y) (f : X → B) :
    (∑ i : {i // a i = y}, f i.val) = ∑ i, if a i = y then f i else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => a i = y)
    (fun i => if a i = y then f i else 0)]
  have g : (∑ i : {i // ¬ a i = y}, if a i.val = y then f i.val else 0) = 0 :=
    Finset.sum_eq_zero (fun i _ => ite_eq_right i.property)
  rw [g, add_zero]
  exact Finset.sum_congr rfl fun i _ => (ite_eq_left i.property).symm

omit [Fintype Y] in
theorem fiber_marks (c : Closed G) (a : X → Y) (w : T → Ends W) (y : Y) :
    (∑ i : {i // a i = y}, siteMarks G w i.val) =
      ∑ z, if a (owner c z) = y then edgeMarks w z else 0 := by
  rw [fiber_sum a y (siteMarks G w),← (Equiv.ofBijective _ c).sum_comp,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ∑ j : (G i).I, if a (owner c (atEdge G ⟨i,j⟩)) = y
    then edgeMarks w (atEdge G ⟨i,j⟩) else 0
  simp only [owner_at]
  by_cases b : a i = y
  · simp only [b,ite_true]
    rfl
  simp [b]

omit [Fintype E] [Fintype Y] in
theorem collected_marks (G : X → Ports E) (a : X → Y) (w : T → Ends W) (y : Y) :
    siteMarks (collectPorts G a) w y = ∑ i : {i // a i = y}, siteMarks G w i.val := by
  unfold siteMarks
  erw [Fintype.sum_sigma]
  rfl

theorem prod_fibers (a : X → Y) (f : X → ℂ) :
    (∏ y, ∏ i : {i // a i = y}, f i.val) = ∏ i, f i := by
  rw [← (Equiv.sigmaFiberEquiv a).prod_comp f,Fintype.prod_sigma]
  rfl

end Holant.Layout.Compression

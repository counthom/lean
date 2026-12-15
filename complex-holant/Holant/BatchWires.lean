import Holant.GraphFusion

/-!
# Measured edges with opposite auxiliary strands

The left summand indexes all measured edges. At the positive end
of such an edge the new slot carries a dual strand, and conversely
at its negative end.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression.Fusion
open Classical Replica Residual Network Tower Measurement Measurement.Closing Measurement.Device

variable {M U X T Y : Type} [Fintype M] [Fintype U] [Fintype X]
    {p : Port} {q : U → Port} {G : X → Ports (M ⊕ U)}
    {k : Subfield ℂ} {Γ : Menu} {ps : List Port}

abbrev wires (M : Type) (p : Port) (q : U → Port) : M ⊕ U → Port :=
  Sum.elim (fun _ => p) q

abbrev paired (p : Port) := port (ends p.wire)
abbrev enlarged (M : Type) (p : Port) (q : U → Port) := wires M (paired p) q

def forget (z : Ends (enlarged M p q)) : Ends (wires M p q)
  | (.inl i,b) => (z (.inl i,b)).1
  | (.inr j,b) => z (.inr j,b)

def aux (z : Ends (enlarged M p q)) (i : M) (b : Bool) : p.ι := (z (.inl i,b)).2

variable (w : T → Ends (enlarged M p q)) (σ : Equiv.Perm M)

def extra (i : M) (b : Bool) := marks (p.wire.side (!b)) (fun t => aux (w t) i b)

def linkMarks (i : M) := extra w i false + extra w (σ i) true

def link (i : M) (t : T) : ℂ := delta (aux (w t) (σ i) true) (aux (w t) i false)

omit [Fintype M] [Fintype U] in
theorem link_realized (h : Has k Γ p.wire 1) (i : M) :
    Realized k Γ (linkMarks w σ i) (link w σ i) := by
  refine ⟨_,ends p.wire,_,fun t => (aux (w t) i false,aux (w t) (σ i) true),actual h,rfl,?_⟩
  intro t
  simp [Matrix.one_apply,link,delta,eq_comm]

omit [Fintype M] [Fintype U] in
theorem extra_marks (i : M) (b : Bool) :
    edgeMarks w (.inl i,b) =
      edgeMarks (fun t => forget (w t)) (.inl i,b) + extra w i b := by
  change marks ((ends p.wire).side b) (fun t => w t (.inl i,b)) = _
  rw [ends,Bundle.side_pair,Bundle.side_dual]
  rfl

variable (c : Closed G) (a : X → Y)
def loc (c : Closed G) (a : X → Y) (i : M) (b : Bool) := a (owner c (.inl i,b))

def Inside (c : Closed G) (a : X → Y) (σ : Equiv.Perm M) :=
  ∀ i, loc c a (σ i) true = loc c a i false

variable [DecidableEq Y]

omit [Fintype U] [Fintype X] in
theorem links_by_batch (h : Inside c a σ) (y : Y) :
    (∑ i : {i // loc c a i false = y}, linkMarks w σ i.val) =
      ∑ i, ∑ b, if loc c a i b = y then extra w i b else 0 := by
  let f (i : M) := if loc c a i true = y then extra w i true else 0
  rw [fiber_sum (fun i => loc c a i false) y (linkMarks w σ)]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib]
  rw [← Equiv.sum_comp σ f,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [f,h i,linkMarks]
  split <;> simp [add_comm]

end Holant.Layout.Compression.Fusion

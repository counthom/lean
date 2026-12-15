import Holant.BatchCut

/-!
# The open graph with the opposite strands

The positive dummy end at σ i is paired with the negative end at i.
This is the orientation in the physical matching matrix. The equality
holds before any selection of the measurement outcomes.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression.Fusion
open Classical Replica Residual Network Tower Measurement Measurement.Closing Measurement.Device

variable {M U X T Y : Type} [Fintype M] [Fintype U] [Fintype X]
    {p : Port} {q : U → Port} {G : X → Ports (M ⊕ U)}
    {k : Subfield ℂ} {Γ : Menu} {ps : List Port}
variable [DecidableEq M] [DecidableEq U]
variable [Fintype Y] [DecidableEq Y] {c : Closed G} {a : X → Y} {σ : Equiv.Perm M}
    {x : State (wires M p q) G}

abbrev Tests (M : Type) (p : Port) (q : U → Port) :=
  Boundary (physical (enlarged M p q)) × Boundary (physical (enlarged M p q))

def test (t : Tests M p q) : Ends (enlarged M p q) := assign t.1 t.2

omit [Fintype U] [Fintype M] [DecidableEq M] [DecidableEq U] in
theorem forget_test (u v : M → p.ι × p.ι) (w : Boundary (physical q)) :
    forget (test (M := M) (p := p) (q := q)
      (merge (paired p) q u w,merge (paired p) q v w)) =
      assign (W := wires M p q) (merge p q (fun i => (u i).1) w)
        (merge p q (fun i => (v i).1) w) := by
  funext ⟨i,b⟩
  cases i <;> cases b <;> rfl

omit [Fintype U] [Fintype M] [DecidableEq M] [DecidableEq U] in
theorem straight_eq (p : Port) (σ : Equiv.Perm M) (i : M) (r : p.ι) :
    straight (coords M p) σ (fun _ => rfl) i r = r := by
  change (Fintype.equivFin p.ι).symm (Fintype.equivFin p.ι r) = r
  exact Equiv.symm_apply_apply _ _

omit [Fintype U] [DecidableEq M] [DecidableEq U] in
theorem test_links (σ : Equiv.Perm M) (u v : M → p.ι × p.ι) (w : Boundary (physical q)) :
    (∏ i, link (test (M := M) (p := p) (q := q)) σ i
      (merge (paired p) q u w,merge (paired p) q v w)) =
    dummy (coords M p) σ (fun _ => rfl) (fun i => (u i).2) (fun i => (v i).2) := by
  rw [dummy,of_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [straight_eq]
  rfl

def Batched (c : Closed G) (a : X → Y) (σ : Equiv.Perm M) (x : State (wires M p q) G)
    (z : State (enlarged M p q) (collectPorts G a)) : Prop :=
  ∀ y t, tensor z y (restrictEnds (collectPorts G a) (test t) y) = response test x a c σ y t

theorem batch_cut (h : Inside c a σ) (u : Available k Γ x) (g : Has k Γ p.wire 1) :
    ∃ z : State (enlarged M p q) (collectPorts G a), Available k Γ z ∧ Batched c a σ x z ∧
      cut (c.collect a) z = auxiliary (cut c x) (dummy (coords M p) σ (fun _ => rfl)) := by
  obtain ⟨z,r,s,l⟩ := batch_graph test h u g
  refine ⟨z,r,s,?_⟩
  ext i j
  change (∑ w, cutTensor (c.collect a) z (merge (paired p) q i w) (merge (paired p) q j w)) =
    (∑ w, cutTensor c x (merge p q (fun m => (i m).1) w)
      (merge p q (fun m => (j m).1) w)) *
    dummy (coords M p) σ (fun _ => rfl) (fun m => (i m).2) (fun m => (j m).2)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [cut_entry,cut_entry]
  have e := l (merge (paired p) q i w,merge (paired p) q j w)
  rw [forget_test,test_links] at e
  exact e

end Holant.Layout.Compression.Fusion

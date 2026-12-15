import Holant.TiedStack

/-! # All full retained sectors remain full on the grouped network -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied.Grouped
open Classical Replica Residual Network Tower Compression Compression.Sheets
variable {K M U X : Type} [Fintype K] [DecidableEq K] [Fintype M] [Fintype U]
    [Fintype X] {R : M ⊕ U → Edge} {N : X → Node R} {x : Data R N}
variable {r : Scheme K}
variable {i : X} {j : (N i).I} {s : (edgeAt N i j).I} {t : CopiesAt K ((N i).edge j)}

theorem returns (d : Focus K R ((N i).edge j) t s) (h : Returns x i j s) :
    Returns (stack K x) i ⟨j,t⟩ (pick R _ t s) := by
  let L := Matrix.reindexAlgEquiv ℂ ℂ d.read
  let B := returnSpan (stack K x) i ⟨j,t⟩ (pick R _ t s)
  have f : ∀ a ∈ B.comap L.toLinearMap, ∀ b ∈ B.comap L.toLinearMap,
      a*b ∈ B.comap L.toLinearMap := by
    intro a u b v
    change L (a*b) ∈ B
    rw [map_mul]
    exact return_mul u v
  have g : (1 : Sq ((edgeAt N i j).V s)) ∈ B.comap L.toLinearMap := by
    apply Visibility.tied (S := {A | ReturnAt x i j s A}) (Fintype.card (Neighbour d.layer))
      (fun _ a _ b => ReturnAt.mul a b) h f
    intro A a
    change L (_ • A) ∈ B
    rw [map_smul]
    exact Submodule.subset_span (cut a d)
  change L 1 ∈ B at g
  rw [map_one] at g
  exact g

def RetainedCuts (x : Data R N) :=
  ∀ i j, retained ((N i).edge j) → ∀ s, Returns x i j s

omit [Fintype K] [DecidableEq K] [Fintype M] [Fintype U] in
theorem retained_edge (e : M ⊕ U) (t : CopiesAt K e) :
    retained (Sheets.edge e t) ↔ retained e := by cases e <;> rfl

theorem full (K : Type) [Fintype K] [DecidableEq K] (h : RetainedCuts x) :
    RetainedCuts (stack K x) := by
  rintro i ⟨j,t⟩ e s
  have a := (retained_edge ((N i).edge j) t).mp e
  obtain ⟨b,rfl⟩ := (pick R ((N i).edge j) t).surjective s
  exact returns (focus R _ t b a) (h i j a b)

end Holant.Layout.Tied.Grouped

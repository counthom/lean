import Holant.FoldNetwork

/-! # The unseparated graph follows the separated orbit limit -/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Compression

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ Δ : Menu} {x y : Data R N}

theorem assemble_limit (h : InOrbit (Vertex.wire (vertices R N)) x y) :
    Limit (collapse x) (assemble y) := by
  refine zClosure_map (d := cells) (F := assemble) ?_ h ?_
  · rintro ⟨⟨i,u⟩,a⟩
    let b := (panelAt (physicalTypes R) (layout N) i).place.symm a
    change PolyFn cells (fun v : Data R N => (∑ t, full R N v i t) b)
    simp only [Finset.sum_apply,full,mulVec,dotProduct]
    refine PolyFn.sum fun t => PolyFn.sum fun r => (PolyFn.const _ _).mul ?_
    exact PolyFn.var (cells (U := Vertex.Space (vertices R N))) ⟨⟨i,t⟩,(piece R N i t).place r⟩
  rintro _ ⟨g,rfl⟩
  exact mem_zClosure (assemble_change x g)

theorem word_minimum (x : Data R N) :
    ∃ y, InOrbit (Vertex.wire (vertices R N)) x y ∧ BalancedList (catalogue y) := by
  obtain ⟨y,h,g⟩ := indexed_minimum (Vertex.wire (vertices R N)) x
  refine ⟨y,h,balanced_iff.mpr fun M => ?_⟩
  rw [catalogue,named,total_listed]
  exact g M

variable {i : X} {j : (N i).I} {s : (edgeAt N i j).I}

theorem Returns.separate (r : Returns x i j s) (L : Sq ((edgeAt N i j).V s))
    (h : ∀ t, L * (words x i).rows j s t = 0) : L = 0 := by
  apply r.supported.mul_right_cancel
  rw [Matrix.zero_mul,Matrix.mul_sum]
  exact Finset.sum_eq_zero fun t _ => by rw [← Matrix.mul_assoc,h t,Matrix.zero_mul]

theorem off_target {A : Type} [Fintype A] [DecidableEq A] (T : Sectors A)
    {r t : T.I} (e : r ≠ t) (b : Bool) : (T.target r b)ᴴ * T.target t b = 0 := by
  cases b
  · have g := congrArg bar (T.disjoint e)
    rw [bar.mul,bar.adj,show bar (0 : Matrix (T.V r) (T.V t) ℂ) = 0 by ext; simp [bar.entry]] at g
    exact g
  exact T.disjoint e

theorem rowAt_sum {I J : Type} [DecidableEq I] [Fintype J] {B : I → Type}
    (T : J → (∀ i, B i) → ℂ) (i : I) :
    rowAt (∑ j, T j) i = ∑ j, rowAt (T j) i := by
  ext
  simp only [rowAt,of_apply,Matrix.sum_apply,Finset.sum_apply]

end Holant.Layout.Network

import Holant.CoarseRows

/-! # The induced change exists simultaneously on every coarse sector -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Refinement
open Classical Replica Residual Compression
variable {E X : Type} [Fintype E] [Fintype X] {R A : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {Γ : Menu}
variable (d : BlocksOf R A) (p : LabelsFor k Γ A (layout N))
    {x y : Data A p.node}

theorem induce (g : Change) :
    ∃ f : Change, ∀ e s b u, f.matrix ((small R e s).side b) *
      ((d e s).take b * (A e).sectors.source u b) =
        (d e s).take b * (A e).sectors.source u b * g.matrix ((small A e u).side b) := by
  let X e := fun i => g.matrix (small A e i)
  let Y e := fun i => (g.matrix (small A e i).dual)ᵀ
  obtain ⟨f,l,r⟩ := assign_matrices (W := localType R)
    (fun z => (d z.1 z.2).action (X z.1)) (fun z => (d z.1 z.2).action (Y z.1))
    (fun z => (d z.1 z.2).inverse _ _ (fun i => g.cancel _))
  refine ⟨f,fun e s b u => ?_⟩
  cases b
  · have a : f.matrix (small R e s).dual = ((d e s).action (Y e))ᵀ := r ⟨e,s⟩
    rw [Bundle.side_f,Bundle.side_f,a,(d e s).negative,show (Y e u)ᵀ =
      g.matrix (small A e u).dual from transpose_transpose _]
  have a : f.matrix (small R e s) = (d e s).action (X e) := l ⟨e,s⟩
  rw [Bundle.side_t,a]
  exact (d e s).positive _ u

theorem merge_action (x : Data A p.node) (g : Change) :
    ∃ f, Faces.move f (merge d p x) = merge d p (Faces.move g x) := by
  obtain ⟨f,h⟩ := induce d g
  refine ⟨f,all_rows fun i t => ?_⟩
  rw [Faces.move,row_move,merge_row,merge_row,mulVec_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Faces.move,row_move,mulVec_mulVec,mulVec_mulVec,across_mul,across_mul]
  exact congrArg (fun M => across M *ᵥ row A p.node x i b)
    (funext fun j => h ((N i).edge j) ((N i).sector t j)
      ((N i).sign j) ((p.node i).sector b j))

theorem merge_poly (i : X) (t : (N i).label.ι) (v : ∀ j, letter R N i t j) :
    PolyFn cells (fun z : Data A p.node => row R N (merge d p z) i t v) := by
  simp only [merge_row,Finset.sum_apply,mulVec,dotProduct]
  refine PolyFn.sum fun b => PolyFn.sum fun r => (PolyFn.const _ _).mul ?_
  exact PolyFn.var (cells (U := Vertex.Space (vertices A p.node))) ⟨⟨i,b⟩,(piece A p.node i b).place r⟩

theorem merge_limit (h : InOrbit (Vertex.wire (vertices A p.node)) x y) :
    InOrbit (Vertex.wire (vertices R N)) (merge d p x) (merge d p y) := by
  refine zClosure_map (d := cells) (F := merge d p) ?_ h ?_
  · rintro ⟨⟨i,t⟩,a⟩
    obtain ⟨v,rfl⟩ := (piece R N i t).place.surjective a
    exact merge_poly d p i t v
  rintro _ ⟨g,rfl⟩
  exact mem_zClosure (merge_action d p x g)

end Holant.Layout.Network.Refinement

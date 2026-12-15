import Holant.FaceBasis

/-! # The change of coordinates on the open boundary -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Strand Frozen
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {x y : Data R N} {t : Choice N} {c : Closed R N}
variable {d : Profile R} {z : TableAt t}


abbrev move (g : Change) (x : Data R N) := actOn (Vertex.wire (vertices R N)) x g

abbrev changes (d : Profile R) (g : Change) (a : E × Bool) : Sq (Space d a) :=
  g.matrix ((small R a.1 (d a)).side a.2)

omit [Fintype X] in
theorem recast_change {e : E} {s r : (R e).sectors.I} (q : s = r)
    (b : Bool) (g : Change) (u v : (R e).sectors.V s) :
    g.matrix ((small R e r).side b) (recast (R := R) (e := e) q u) (recast (R := R) (e := e) q v) =
      g.matrix ((small R e s).side b) u v := by
  subst r
  rfl

theorem read_matrix (c : Closed R N) (h : Fits t d) (g : Change) :
    (across (fun p : Incidence R N => g.matrix (word R N p.1 (t p.1) p.2))).submatrix
      (place c h) (place c h) = across (changes d g) := by
  ext u v
  rw [submatrix_apply,across,across,of_apply,of_apply]
  exact Fintype.prod_equiv c.equiv _ _ fun p =>
    recast_change (R := R) (e := (address R N p).1) (h p) (address R N p).2 g
      (u (c.equiv p)) (v (c.equiv p))

variable [DecidableEq E]

theorem read_move (c : Closed R N) (h : Fits t d) (g : Change) (z : TableAt t) :
    read c h (move g z) = across (changes d g) *ᵥ read c h z := by
  rw [read,move,row_move,read,← read_matrix c h g,submatrix_mulVec_equiv,
    Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

theorem sample_move (c : Closed R N) (h : Fits t d) (g : Change) (x : Data R N) :
    sample c h (move g x) = across (changes d g) *ᵥ sample c h x := by
  have e : move g (merge t x) = merge t (move g x) :=
    funext fun _ => OpenProduct.change_tensor (grouping t) g (fun i => x ⟨i,t i⟩)
  rw [sample,← e,read_move]
  rfl

omit [DecidableEq E] in
theorem poly_sample (c : Closed R N) (h : Fits t d) (u : Bounds d) :
    PolyFn cells (fun x : Data R N => sample c h x u) := by
  simp only [sample_eq]
  refine PolyFn.prod fun i => ?_
  exact PolyFn.var (cells (U := Vertex.Space (vertices R N)))
    ⟨⟨i,t i⟩,(piece R N i (t i)).place (fun j => place c h u ⟨i,j⟩)⟩

end Holant.Layout.Network.Faces

import Holant.Contraction

/-!
# Exact evaluation at the common minimum for each assignment
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

abbrev Choice (N : X → Node R) := ∀ i, (N i).label.ι

def value (x : Data R N) (t : Choice N) :=
  contraction R N (fun i => original R N x i (t i))

def numerical (y : Data R N) (t : Choice N) :=
  contraction R N (fun i => full R N y i (t i))

theorem poly_value (t : Choice N) : PolyFn cells (fun y : Data R N => numerical y t) := by
  unfold numerical contraction full
  refine PolyFn.sum fun z => PolyFn.prod fun i => ?_
  simp only [mulVec,dotProduct]
  refine PolyFn.sum fun a => (PolyFn.const _ _).mul ?_
  exact PolyFn.var (cells (U := Vertex.Space (vertices R N))) ⟨⟨i,t i⟩,(piece R N i (t i)).place a⟩

theorem row_move (x : Data R N) (g : Change) (i : X) (t : (N i).label.ι) :
    row R N (actOn (Vertex.wire (vertices R N)) x g) i t =
      across (fun j => g.matrix (word R N i t j)) *ᵥ row R N x i t := by
  have e := (piece R N i t).matrix g
  let p := piece R N i t
  change g.run p.slots (x ⟨i,t⟩) ∘ p.place = _
  erw [g.run_eq,← e,submatrix_mulVec_equiv]
  have he : row R N x i t ∘ p.place.symm = x ⟨i,t⟩ := by
    funext z
    exact congrArg (x ⟨i,t⟩) (p.place.apply_symm_apply z)
  erw [he]

theorem value_move (c : Closed R N) (x : Data R N) (g : Change) (t : Choice N) :
    numerical (actOn (Vertex.wire (vertices R N)) x g) t = value x t := by
  obtain ⟨f,_,_,e⟩ := rotate R N g
  let L : Frames R N (fun i => letter R N i (t i)) :=
    fun i j => target R N i (t i) j * g.matrix (word R N i (t i) j)
  have he (i j) : f.matrix (boundary R N i j) * L i j = source R N i (t i) j := by
    unfold L
    rw [← Matrix.mul_assoc]
    exact e _ _ _
  have hx (i : X) :
      full R N (actOn (Vertex.wire (vertices R N)) x g) i (t i) =
      across (L i) *ᵥ row R N x i (t i) := by
    rw [full,row_move,mulVec_mulVec,across_mul]
  rw [numerical,value]
  simp_rw [hx]
  exact (c.same L _ (fun i => row R N x i (t i)) f he).symm

theorem Minimum.value (h : Minimum k k' Γ R N x y) (c : Closed R N) (t : Choice N) :
    numerical y t = Network.value x t := by
  refine (poly_value t).equal (.const _ _) h.orbit ?_
  rintro _ ⟨g,rfl⟩
  exact value_move c x g t

end Holant.Layout.Network

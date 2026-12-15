import Holant.StrandSystem

/-!
# Changes of strand coordinates also act on the unsplit sectors

The inverse transpose condition follows from taking a tensor product
on each sector. This works even when an edge is a self-loop.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual Reversed Tower Network

variable {E X : Type} {W : E → Port}
variable (d : ∀ e, System (W e)) (N : X → Node (old d))
variable [Fintype E] [Fintype X]

abbrev atStrand (g : Change) (e : E) (s : (d e).S) (b : Bool) (k : (d e).K) :=
  g.matrix ((small (pieces d) ⟨e,k⟩ s).side b)

omit [Fintype X] in
theorem combine (g : Change) :
    ∃ f : Change, ∀ e s b, f.matrix ((small (old d) e s).side b) =
      across (atStrand d g e s b) := by
  let L (a : Piece (old d)) := across (atStrand d g a.1 a.2 true)
  let T (a : Piece (old d)) := (across (atStrand d g a.1 a.2 false))ᵀ
  have r (a : Piece (old d)) : T a * L a = 1 := by
    unfold T L
    rw [across_transpose,across_mul]
    have w (j) : (atStrand d g a.1 a.2 false j)ᵀ * atStrand d g a.1 a.2 true j = 1 :=
      g.cancel _
    simp only [w,across_one]
  obtain ⟨f,p,n⟩ := assign_matrices (W := localType (old d)) L T r
  refine ⟨f,fun e s b => ?_⟩
  cases b
  · exact (n ⟨e,s⟩).trans (transpose_transpose _)
  exact p ⟨e,s⟩

abbrev beforeWire := Vertex.wire (vertices (old d) N)
abbrev afterWire := Vertex.wire (vertices (pieces d) (split d N))

theorem before_ext {x y : Before d N} (h : ∀ i t,
    row (old d) N x i t = row (old d) N y i t) : x = y := by
  funext z a
  obtain ⟨b,rfl⟩ := (piece (old d) N z.1 z.2).place.surjective a
  exact congrFun (h z.1 z.2) b

theorem regroup_action (x : Before d N) (g : Change) :
    ∃ f, actOn (beforeWire d N) x f =
      regroup d N (actOn (afterWire d N) (ungroup d N x) g) := by
  obtain ⟨f,e⟩ := combine d g
  refine ⟨f,before_ext d N fun i t => ?_⟩
  rw [row_move,regroup_row,row_move,ungroup_row]
  let M (j : (N i).I) := atStrand d g ((N i).edge j) ((N i).sector t j) ((N i).sign j)
  have he : (fun j => f.matrix (word (old d) N i t j)) = fun j => across (M j) :=
    funext fun _ => e _ _ _
  rw [he]
  exact group_action (V := spaces d N i t) (U := spaces d N i t) M
    (row (old d) N x i t ∘ joinSlots d N i t)

theorem regroup_limit {x : Before d N} {y : After d N}
    (h : InOrbit (afterWire d N) (ungroup d N x) y) :
    InOrbit (beforeWire d N) x (regroup d N y) := by
  refine zClosure_map (d := cells) (F := regroup d N) ?_ h ?_
  · rintro ⟨⟨i,t⟩,a⟩
    exact PolyFn.var (cells (U := Vertex.Space (vertices (pieces d) (split d N))))
      ⟨⟨i,t⟩,(piece (pieces d) (split d N) i t).place
        ((joinSlots d N i t).symm ((piece (old d) N i t).place.symm a))⟩
  rintro _ ⟨g,rfl⟩
  exact mem_zClosure (regroup_action d N x g)

end Holant.Layout.Strand

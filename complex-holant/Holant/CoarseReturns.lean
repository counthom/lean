import Holant.CoarseKept

/-! # A sector visible in a full coarse block is full after refinement -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Refinement
open Classical Replica Residual Compression
variable {E X : Type} [Fintype E] [Fintype X] {R A : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {Γ : Menu}
variable (d : BlocksOf R A) (p : LabelsFor k Γ A (layout N))
    {x y : Data A p.node}
variable {i : X} {j : (N i).I} {s : (edgeAt N i j).I} {u : (edgeAt p.node i j).I}
    (q : Reader (d ((N i).edge j) s) u ((N i).sign j))

theorem kill_term (t : (N i).label.ι)
    (q : Reader (d ((N i).edge j) ((N i).sector t j)) u ((N i).sign j))
    (L : Sq ((edgeAt p.node i j).V u))
    (m : Faces.Missing x ⟨i,j⟩ u L) (b : (p.node i).label.ι) :
    q.extend L * rowAt (across (includeAt d p i t b) *ᵥ row A p.node x i b) j = 0 := by
  rw [row_frame,← Matrix.mul_assoc,← Matrix.mul_assoc]
  suffices h : q.extend L * includeAt d p i t b j * rowAt (row A p.node x i b) j = 0 by
    rw [h,Matrix.zero_mul]
  apply q.kill L ((p.node i).sector b j)
  intro e
  subst u
  change L * rowAt (row A p.node x i b) j = 0
  by_cases a : row A p.node x i b ≠ 0
  · exact m ⟨⟨b,a⟩,rfl⟩
  rw [not_ne_iff.mp a]
  exact Matrix.mul_zero _

include q in
theorem detect (r : Returns (merge d p x) i j s)
    (L : Sq ((edgeAt p.node i j).V u)) (m : Faces.Missing x ⟨i,j⟩ u L) : L = 0 := by
  apply q.inject L
  apply r.separate
  rintro ⟨⟨t,_⟩,e⟩
  change (N i).sector t j = s at e
  subst s
  change q.extend L * rowAt (row R N (merge d p x) i t) j = 0
  rw [merge_row,rowAt_sum,Matrix.mul_sum]
  exact Finset.sum_eq_zero fun b _ => kill_term d p t q L m b

include q in
theorem returns (r : Returns (merge d p x) i j s) : Returns x i j u := by
  obtain ⟨y,h,g⟩ := word_minimum x
  apply Returns.lift _ h
  apply returns_of_support g
  exact supported_of_separation _ (detect d p q (r.transport (merge_limit d p h)))

end Holant.Layout.Network.Refinement

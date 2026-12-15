import Holant.PathData

/-!
# All tests on a string followed by one branching vertex
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual

variable {k : Subfield ℂ} {Γ : Menu} {p q : Point} {J : Type} [Fintype J] [DecidableEq J]
  {b : J → Point} {l : Line k Γ p q} {c : Branch k Γ q b} {s : p.S} {r : q.S}

def joined (l : Line k Γ p q) (c : Branch k Γ q b) (t : l.Z × c.T) :=
  Join.row (l.M t.1 * c.f t.2)

variable (x : l.Entry s r) (y : c.Entry r)

def row := Join.row (x.L * y.Rᵀ)
def frames := frontMatrix x.F (fun j => (b j).out (y.mark j))

theorem framed (i : Option J) : Frame (frames x y i) :=
  frame_front x.frame (fun j => (b j).reverse _) i

theorem join_eq : joined l c (x.label,y.label) = p.E s * row x y * (across (frames x y))ᵀ := by
  unfold joined
  rw [y.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,x.eq,Matrix.mul_assoc _ x.L y.Rᵀ,row_frames]
  rfl

theorem unit : IsUnit (row x y * (row x y)ᴴ) := (Join.row_full y.full).mpr x.left

variable (h : SlotControl k Γ p.w p.E) (u : l.Covers) (v : c.Covers)
include h u v

theorem tests : Full k Γ (l.z ⊙ₕ c.t) p.w (front l.a (fun j => (b j).w.dual)) p.E
    (joined l c) := by
  refine ⟨Rows.attach l.expose c.rows,l.labels.pair c.labels,h,fun a => ?_⟩
  obtain ⟨r,⟨d⟩⟩ := u a
  obtain ⟨f⟩ := v r
  exact ⟨(d.label,f.label),_,inferInstance,frames d f,row d f,framed d f,join_eq d f,unit d f⟩

theorem partitions : SlotTests (row x y) :=
  (tests h u v).partitions (framed x y) (join_eq x y) (unit x y)

theorem same {r' : q.S} (x' : l.Entry s r') (y' : c.Entry r') (j : J) :
    ToSlot (row x y) (some j) = ToSlot (row x' y') (some j) :=
  (tests h u v).shared (framed x y) (join_eq x y) (unit x y)
    (framed x' y') (join_eq x' y') (unit x' y') (some j)

end Holant.Layout.Path

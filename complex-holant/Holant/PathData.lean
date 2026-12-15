import Holant.PathTransfers

/-!
# Open strings of vertex words

Only the incident sectors at the ends are kept separate. The remaining
ports form a single spectator bundle. A string is read on a sector by
precomposing at its right end. This convention includes the empty string
without needing any physical projector onto a sector.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual

structure Point where
  A : Type
  [af : Fintype A]
  [ad : DecidableEq A]
  w : Bundle A
  S : Type
  [sf : Fintype S]
  [sd : DecidableEq S]
  V : S → Type
  [vf : ∀ s, Fintype (V s)]
  [vd : ∀ s, DecidableEq (V s)]
  [vn : ∀ s, Nonempty (V s)]
  E : ∀ s, Matrix A (V s) ℂ
  frame : ∀ s, Frame (E s)

attribute [instance] Point.af Point.ad Point.sf Point.sd Point.vf Point.vd Point.vn

def Point.out (p : Point) (s : p.S) := (p.E s)ᴴᵀ

theorem Point.reverse (p : Point) (s : p.S) : Frame (p.out s) := by
  have he : (p.out s)ᴴ = (p.E s)ᵀ := by ext; simp [out]
  rw [frame_iff,he,out,← transpose_mul,(p.frame s).eq,transpose_one]

variable {k : Subfield ℂ} {Γ : Menu} {p q : Point} {J : Type} [Fintype J] [DecidableEq J]
  {b : J → Point}

structure Line (k : Subfield ℂ) (Γ : Menu) (p q : Point) where
  A : Type
  [af : Fintype A]
  [ad : DecidableEq A]
  a : Bundle A
  Z : Type
  [zf : Fintype Z]
  [zd : DecidableEq Z]
  z : Bundle Z
  labels : Alphabet k Γ z
  M : Z → Matrix (p.A × A) q.A ℂ
  expose : Slices k Γ z ((p.w ⊙ₕ a) ⊙ₕ q.w.dual) (fun u x => M u x.1 x.2)

attribute [instance] Line.af Line.ad Line.zf Line.zd

structure Line.Entry (l : Line k Γ p q) (s : p.S) (r : q.S) where
  label : l.Z
  B : Type
  [bf : Fintype B]
  [bd : DecidableEq B]
  F : Matrix l.A B ℂ
  frame : Frame F
  L : Matrix (p.V s × B) (q.V r) ℂ
  eq : l.M label * q.E r = (p.E s ⊗ₖ F) * L
  left : IsUnit (Join.flatten L * (Join.flatten L)ᴴ)
  right : ColumnFull L

attribute [instance] Line.Entry.bf Line.Entry.bd

def Line.Covers (l : Line k Γ p q) := ∀ s, ∃ r, Nonempty (l.Entry s r)

structure Branch (k : Subfield ℂ) (Γ : Menu) (q : Point) (b : J → Point) where
  T : Type
  [tf : Fintype T]
  [td : DecidableEq T]
  t : Bundle T
  labels : Alphabet k Γ t
  f : T → Matrix q.A (∀ j, (b j).A) ℂ
  rows : Rows k Γ t q.w (fun j => (b j).w.dual) f

attribute [instance] Branch.tf Branch.td

structure Branch.Entry (c : Branch k Γ q b) (r : q.S) where
  label : c.T
  mark : ∀ j, (b j).S
  R : Matrix (∀ j, (b j).V (mark j)) (q.V r) ℂ
  eq : c.f label = q.E r * Rᵀ * (across (fun j => (b j).out (mark j)))ᵀ
  full : ColumnFull R
  sites : ∀ j, IsUnit (Join.flatten (sliceSite R j) * (Join.flatten (sliceSite R j))ᴴ)

def Branch.Covers (c : Branch k Γ q b) := ∀ r, Nonempty (c.Entry r)

end Holant.Layout.Path

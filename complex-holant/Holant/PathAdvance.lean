import Holant.PathRanks

/-!
# Extension along a prescribed branch

The physical line is chosen before the sector and word. Every compatible
entry on that branch survives the extension, with its own spectator frame.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual

variable {k : Subfield ℂ} {Γ : Menu} {p q : Point} {J : Type} [Fintype J] [DecidableEq J]
  {b : J → Point} {l : Line k Γ p q} {c : Branch k Γ q b} {s : p.S} {r : q.S}

abbrev ends (l : Line k Γ p q) (b : J → Point) := front l.a (fun j => (b j).w.dual)

def Line.step (l : Line k Γ p q) (c : Branch k Γ q b) (j : J) : Line k Γ p (b j) where
  A := (tail (ends l b) (some j)).ι
  a := (tail (ends l b) (some j)).slots
  Z := l.Z × c.T
  z := l.z ⊙ₕ c.t
  labels := l.labels.pair c.labels
  M u := exitAt (ends l b) (some j) (joined l c u)
  expose := exit_cone (Rows.attach l.expose c.rows) (some j)

variable (x : l.Entry s r) (y : c.Entry r) (j : J)

def Line.Entry.step : (l.step c j).Entry s (y.mark j) where
  label := (x.label,y.label)
  B := ∀ i, Others (Join.At x.B (fun j => (b j).V (y.mark j))) (some j) i
  F := restFrame (ends l b) (some j) (frames x y)
  frame := rest_frame _ _ (framed x y)
  L := turn (row x y) (some j)
  left := turn_left _ (unit x y)
  right := turn_right j x.right (y.sites j)
  eq := by
    dsimp only [Line.step]
    erw [join_eq x y,exit_frame,Matrix.mul_assoc]
    have h : (frames x y (some j))ᵀ * (b j).E (y.mark j) = 1 := by
      dsimp only [frames,frontMatrix,Point.out]
      rw [transpose_transpose]
      exact ((b j).frame _).eq
    erw [h,Matrix.mul_one]
    rfl

theorem Line.Covers.step (u : l.Covers) (v : c.Covers) : (l.step c j).Covers := by
  intro t
  obtain ⟨r,⟨a⟩⟩ := u t
  obtain ⟨d⟩ := v r
  exact ⟨d.mark j,⟨a.step d j⟩⟩

end Holant.Layout.Path

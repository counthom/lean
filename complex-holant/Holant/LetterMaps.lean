import Holant.LetterLine

/-! # Writing and reading the line label coherently -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual Reversed Tower Network Measurement
variable {k : Subfield ℂ} {Γ : Menu} {p : Port}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {l : Bundle I} {A : Type} [Fintype A] [DecidableEq A] {a : Bundle A} (P : I → Sq A)

def writeLabel : Matrix (A × I) A ℂ := Matrix.of fun z y => P z.2 z.1 y
def readLabel : Matrix A (A × I) ℂ := Matrix.of fun y z => P z.2 y z.1

omit [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Nonempty I] in
theorem writeLabel_available (e : Exposed k Γ l a P) :
    HasMap k Γ (a ⊙ₕ l) a (writeLabel P) :=
  Draw.perm (.prod (.comm _ _) (.refl _)) (Draw.perm (.symm (.assoc _ _ _)) e)

omit [Fintype A] [DecidableEq A] [DecidableEq I] [Nonempty I] in
theorem readLabel_available (z : Alphabet k Γ l) (e : Exposed k Γ l a P) :
    HasMap k Γ a (a ⊙ₕ l) (readLabel P) := by
  have t : Exposed k Γ l.dual a P := by
    apply Draw.without_change (Draw.join (i := l) (z.two false false) e)
    rintro ⟨i,x,y⟩
    simp [delta]
  exact Draw.perm (.assoc _ _ _) (Draw.perm (.comm _ _) t)

variable (r : Measurement.Resolution P)
include r

omit [DecidableEq I] [Nonempty I] in
theorem label_retract : readLabel P * writeLabel P = 1 := by
  ext i j
  rw [← r.complete,Matrix.sum_apply,mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun M => M i j) ((r.idempotent s).eq)

omit [Nonempty I] in
theorem label_image : writeLabel P * readLabel P = ∑ i, P i ⊗ₖ letter i := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change (P i * P j) a b = _
  rw [Matrix.sum_apply,Fintype.sum_eq_single i]
  · by_cases e : i = j
    · subst j
      rw [(r.idempotent i).eq]
      simp [letter]
    rw [r.disjoint i j e]
    simp [letter,e]
  intro s h
  simp [letter,h]

omit [Nonempty I] in
theorem label_projection (i : I) :
    readLabel P * (P i ⊗ₖ letter i) * writeLabel P = P i := by
  have t : readLabel P * (P i ⊗ₖ letter i) = P i * readLabel P := by
    ext x ⟨y,j⟩
    rw [mul_apply,Fintype.sum_prod_type]
    change _ = (P i * P j) x y
    by_cases h : i = j
    · subst j
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Fintype.sum_eq_single i]
      · simp [letter,readLabel]
      intro k e
      simp [letter,e.symm]
    rw [r.disjoint i j h]
    simp [letter,h]
  rw [t,Matrix.mul_assoc,label_retract P r,Matrix.mul_one]

end Holant.Layout.Strand

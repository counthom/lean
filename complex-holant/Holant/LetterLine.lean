import Holant.SameExpansion

/-! # A copied alphabet itself carries an available family of lines -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual Reversed Tower Network Measurement
variable {k : Subfield ℂ} {Γ : Menu} {p : Port}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {l : Bundle I} {P : I → Sq p.ι}

def letter (i : I) : Sq I := Matrix.single i i 1

omit [Fintype I] [Nonempty I] in
theorem letter_shown (a : Alphabet k Γ l) : Exposed k Γ l l letter := by
  apply Draw.without_change (a.copy true true false)
  rintro ⟨i,j,t⟩
  by_cases e : i = j ∧ i = t <;> simp [e,trip,letter,single_apply]

omit [Nonempty I] in
theorem letter_resolution : Measurement.Resolution (@letter I _) := by
  have e (i : I) : IsIdempotentElem (letter i) := by
    change Matrix.single i i (1 : ℂ) * Matrix.single i i 1 = _
    rw [single_mul_single_same,one_mul]
    rfl
  exact ⟨e,fun i j h => single_mul_single_of_ne _ _ _ _ h _,
    Matrix.sum_single_one,fun i => rank_one_of_idempotent (e i) (trace_single_eq_same _ _)⟩

abbrev register (l : Bundle I) : LineType := ⟨Tower.port l,I,letter⟩

theorem register_ready (a : Alphabet k Γ l) : LineFamily k Γ (register l).port.wire (register l).proj :=
  ⟨⟨l,a,letter_shown a⟩,letter_resolution⟩

omit [Nonempty I] [DecidableEq I] in
theorem line_partition {A : Type} [Fintype A] [DecidableEq A] {M : I → Sq A}
    (h : Measurement.Resolution M) : Partition M :=
  ⟨fun i j => by
    split
    · subst j
      exact h.idempotent i
    exact h.disjoint _ _ ‹_›,h.partial_resolution.nonzero,h.complete⟩

end Holant.Layout.Strand

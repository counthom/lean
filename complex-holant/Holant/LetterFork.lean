import Holant.LetterMaps

/-! # A physical split recording the sector on a second strand -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual Reversed Tower Network Measurement
variable {k : Subfield ℂ} {Γ : Menu} {p : Port}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {l : Bundle I} {P : I → Sq p.ι}

def recordFork (p : Port) {P : I → Sq p.ι} (a : Alphabet k Γ l) (e : Exposed k Γ l p.wire P)
    (r : Measurement.Resolution P) : Fork k Γ p p (Tower.port l) where
  I := I
  i := l
  P := P
  Q := letter
  J := writeLabel P
  R := readLabel P
  alpha := a
  left := e
  right := letter_shown a
  first := line_partition r
  second := line_partition letter_resolution
  pack := readLabel_available P a e
  unpack := writeLabel_available P e
  retract := label_retract P r
  image := label_image P r

theorem record_exists (hg : Γ.over k) (p : Port)
    (C : Sectors p.ι) (g : I → C.I)
    (a : Alphabet k Γ l) (e : Exposed k Γ l p.wire (fun i => C.P (g i)))
    (r : Measurement.Resolution (fun i => C.P (g i))) :
    ∃ T : System p, T.Legal k Γ ∧ Refinement.Contains (p := p) C T.whole.sectors ∧
      (∀ j, T.part j = p ∨ T.part j = Tower.port l) ∧ Fintype.card T.K = 2 := by
  let f := recordFork p a e r
  obtain ⟨u,h⟩ := part_exists (p := p) f.first
  obtain ⟨v,q⟩ := part_exists (p := Tower.port l) f.second
  let w := realizeFork f u v h q
  refine ⟨w.map.system,?_,?_,?_,Fintype.card_bool⟩
  · exact w.legal ⟨f.i,f.alpha,f.left.tensor f.right (f.alpha.copies hg)⟩ f.unpack f.pack
  · intro j
    refine ⟨g j,?_⟩
    exact ((w.projection j).trans (label_projection _ r j)).symm
  intro b
  cases b
  · exact Or.inr rfl
  exact Or.inl rfl

theorem same_contains (p : Port) :
    Refinement.Contains (p := p) (Compression.oneSector p)
      (unchanged p).map.system.whole.sectors := by
  intro j
  refine ⟨(),?_⟩
  refine Eq.symm (((unchanged p).projection j).trans ?_)
  exact (Matrix.one_mul (1 : Sq p.ι) ▸ (Matrix.one_mul (1 : Sq p.ι)))

end Holant.Layout.Strand

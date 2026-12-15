import Holant.TraceRadical
import Holant.MeasurementExclusions

/-!
# Trace nondegeneracy from a jointly exposed family

Every tester used in the proof is a physical diagram. Coefficients
of linear combinations of words are never treated as classical gates.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical Measurement

variable {A I U : Type} {a : Bundle A} {i : Bundle I} {u : Bundle U}
  {Γ : Menu} {k : Subfield ℂ}

theorem Alphabet.copies [DecidableEq I] (h : Alphabet k Γ i) (hg : Γ.over k) : Copies k Γ i where
  over := hg
  pin s j := (h.pin s j).without_change fun l => by simp [delta,pinFn]
  copy r s t := (h.copy r s t).without_change fun z => by simp [trip,copyFn]

theorem Measurement.Copies.alphabet [DecidableEq I] (h : Copies k Γ i) : Alphabet k Γ i where
  pin s j := (h.pin s j).without_change fun l => by simp [delta,pinFn]
  copy r s t := (h.copy r s t).without_change fun z => by simp [trip,copyFn]

theorem table_admits [Fintype U] {G : Matrix I U ℂ} (hu : Alphabet k Γ u)
    (h : Draw k Γ (i ⊙ₕ u) (fun z => G z.1 z.2)) : Admits k Γ i u G := by
  simpa only [Bundle.dual_dual] using (h.adjoin.asMap.flipIn hu.dual)

variable [Fintype A] {F : I → Sq A} {T : Sq A}

namespace Measurement.Exposed

theorem middle [Fintype U] (h : Exposed k Γ i a F) (ht : Has k Γ a T)
    {G : U → Sq A} (g : Exposed k Γ u a G) (hu : Alphabet k Γ u) :
    Admits k Γ (i ⊙ₕ i) u (Matrix.of fun r s => Tester.probe F T (G s) r) := by
  have he := ((h.product g).product h).test ht
  let e := (Bundle.Perm.assoc i u i).trans
    ((Bundle.Perm.prod (.refl i) (.comm u i)).trans (.symm (.assoc i i u)))
  apply table_admits hu
  apply Draw.without_change (.perm e he)
  rintro ⟨⟨j,l⟩,r⟩
  change (T * (F j * G r * F l)).trace = (T * F j * G r * F l).trace
  simp only [Matrix.mul_assoc]

variable [Fintype I] [IsAlgClosed k] [ConjField k]

theorem tester_triangle (h : Exposed k Γ i a F) (hg : Γ.over k)
    (hi : Alphabet k Γ i) (hq : NoQ k Γ) (ht : Has k Γ a T) :
    ∃ J, InnerInverse (Tester.K F T) J ∧ Triangle (J * Tester.D F T)ᵀ := by
  have hk : Admits k Γ (i ⊙ₕ i) i (Tester.K F T) := h.middle ht h hi
  have hd : Admits k Γ (i ⊙ₕ i) (i ⊙ₕ i) (Tester.D F T) :=
    h.middle ht (h.product h) (hi.pair hi)
  obtain ⟨J,ej,hj⟩ := hk.inner_inverse hg (hi.pair hi) hi
  exact ⟨J,ej,hq.copied_triangle hg hi hi hi ((hj.mul hd).transposed hi (hi.pair hi))⟩

theorem faithful [DecidableEq A] (h : Exposed k Γ i a F) (hg : Γ.over k)
    (hi : Alphabet k Γ i) (hq : NoQ k Γ) {S : Subalgebra ℂ (Sq A)}
    (s : Spans F S) (e : Separates S {T | Has k Γ a T}) : TraceFaithful S :=
  s.faithful e fun _ ht => h.tester_triangle hg hi hq ht

end Measurement.Exposed
end Holant

import Holant.ApproxLift
import Holant.Adjoin

/-!
# Complex coordinates and conjugation

Work over the real part of an algebraically closed, conjugation-stable
subfield. Approximate real and imaginary parts together.
-/

open Filter Topology Polynomial
noncomputable section
namespace Holant.RealDescent
open Classical

abbrev realPart (k : Subfield ℂ) := k.comap Complex.ofRealHom

variable {k : Subfield ℂ} {E K : Subfield ℝ} {a : Approx K E} {x y : ℝ}

theorem real_closed (k : Subfield ℂ) [IsAlgClosed k] : Closed (realPart k) := by
  intro p hp u hu
  let f : realPart k →+* k :=
    (Complex.ofRealHom.comp (realPart k).subtype).codRestrict k (fun x => x.property)
  apply root_mem (p := p.map f) (Polynomial.map_ne_zero hp)
  rw [IsRoot,eval_map,eval₂_map]
  exact ((p.hom_eval₂ (realPart k).subtype Complex.ofRealHom u).symm.trans
    ((congrArg _ hu).trans (map_zero _)))

theorem I_mem (k : Subfield ℂ) [IsAlgClosed k] : Complex.I ∈ k := by
  apply root_mem (p := X^2 - C (-1)) (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero
  simp [IsRoot]

def Both (E : Subfield ℝ) (z : ℂ) := z.re ∈ E ∧ z.im ∈ E

theorem both_of_mem [IsAlgClosed k] [ConjField k] {z : ℂ} (hz : z ∈ k) :
    Both (realPart k) z := by
  change (z.re : ℂ) ∈ k ∧ (z.im : ℂ) ∈ k
  rw [Complex.re_eq_add_conj,Complex.im_eq_sub_conj]
  have hs : (starRingEnd ℂ) z ∈ k := ConjField.closed hz
  have ht : (2 : ℂ) ∈ k := by simp
  exact ⟨k.div_mem (k.add_mem hz hs) ht,k.div_mem (k.sub_mem hz hs) (k.mul_mem ht (I_mem k))⟩

namespace Approx

def read (a : Approx K E) (i : ℕ) (u : ℝ) : ℝ :=
  if h : u ∈ E then (((a.good ⟨u,h⟩).rep.choose i : K) : ℝ) else 0

theorem mem (a : Approx K E) (i : ℕ) (u : ℝ) : a.read i u ∈ K := by
  unfold read
  split
  · exact Subtype.property _
  exact K.zero_mem

theorem read_eq (a : Approx K E) (hx : x ∈ E) :
    seq (fun i => a.read i x) = a.f ⟨x,hx⟩ := by
  simp only [read,dite_eq_left hx]
  exact (a.good ⟨x,hx⟩).rep.choose_spec.1

theorem read_fix (a : Approx K E) (hx : x ∈ K) : ∀ᶠ i in atTop, a.read i x = x :=
  Germ.coe_eq.mp ((a.read_eq (a.le hx)).trans (a.fix _ hx))

theorem add (a : Approx K E) (hx : x ∈ E) (hy : y ∈ E) :
    ∀ᶠ i in atTop, a.read i (x+y) = a.read i x + a.read i y := by
  suffices seq (fun i => a.read i (x+y)) =
      seq (fun i => a.read i x) + seq (fun i => a.read i y) from Germ.coe_eq.mp this
  rw [a.read_eq (E.add_mem hx hy),a.read_eq hx,a.read_eq hy,← map_add]
  rfl

theorem neg (a : Approx K E) (hx : x ∈ E) :
    ∀ᶠ i in atTop, a.read i (-x) = -a.read i x := by
  suffices seq (fun i => a.read i (-x)) = -seq (fun i => a.read i x) from Germ.coe_eq.mp this
  rw [a.read_eq (E.neg_mem hx),a.read_eq hx,← map_neg]
  rfl

theorem mul (a : Approx K E) (hx : x ∈ E) (hy : y ∈ E) :
    ∀ᶠ i in atTop, a.read i (x*y) = a.read i x * a.read i y := by
  suffices seq (fun i => a.read i (x*y)) =
      seq (fun i => a.read i x) * seq (fun i => a.read i y) from Germ.coe_eq.mp this
  rw [a.read_eq (E.mul_mem hx hy),a.read_eq hx,a.read_eq hy,← map_mul]
  rfl

theorem sub (a : Approx K E) (hx : x ∈ E) (hy : y ∈ E) :
    ∀ᶠ i in atTop, a.read i (x-y) = a.read i x - a.read i y := by
  filter_upwards [a.add hx (E.neg_mem hy),a.neg hy] with i h h'
  rw [sub_eq_add_neg,h,h',sub_eq_add_neg]

def atC (a : Approx K E) (i : ℕ) (z : ℂ) : ℂ := ⟨a.read i z.re,a.read i z.im⟩

variable {z w : ℂ}

theorem complex_mem [IsAlgClosed k] (a : Approx (realPart k) E) (i : ℕ) (z : ℂ) :
    a.atC i z ∈ k := by
  rw [← Complex.re_add_im (a.atC i z)]
  exact k.add_mem (a.mem _ _) (k.mul_mem (a.mem _ _) (I_mem k))

theorem complex_fix [IsAlgClosed k] [ConjField k] (a : Approx (realPart k) E) (hz : z ∈ k) :
    ∀ᶠ i in atTop, a.atC i z = z := by
  obtain ⟨hr,hi⟩ := both_of_mem hz
  filter_upwards [a.read_fix hr,a.read_fix hi] with i h h'
  exact Complex.ext h h'

theorem complex_star (a : Approx K E) (hz : Both E z) :
    ∀ᶠ i in atTop, a.atC i (star z) = star (a.atC i z) := by
  filter_upwards [a.neg hz.2] with i h
  exact Complex.ext rfl h

theorem complex_add (a : Approx K E) (hz : Both E z) (hw : Both E w) :
    ∀ᶠ i in atTop, a.atC i (z+w) = a.atC i z + a.atC i w := by
  filter_upwards [a.add hz.1 hw.1,a.add hz.2 hw.2] with i h h'
  exact Complex.ext h h'

theorem complex_mul (a : Approx K E) (hz : Both E z) (hw : Both E w) :
    ∀ᶠ i in atTop, a.atC i (z*w) = a.atC i z * a.atC i w := by
  filter_upwards [a.sub (E.mul_mem hz.1 hw.1) (E.mul_mem hz.2 hw.2),
    a.add (E.mul_mem hz.1 hw.2) (E.mul_mem hz.2 hw.1),
    a.mul hz.1 hw.1,a.mul hz.2 hw.2,a.mul hz.1 hw.2,a.mul hz.2 hw.1]
    with i h h' h₁ h₂ h₃ h₄
  apply Complex.ext <;> simp only [atC,Complex.mul_re,Complex.mul_im,h,h',h₁,h₂,h₃,h₄]

end Approx
end Holant.RealDescent

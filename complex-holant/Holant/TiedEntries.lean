import Holant.TiedClosing

/-!
# Cut entries as sums over unrestricted tuples

Writing the cut with an indicator leaves the domains of summation
unchanged when passing to multiple sheets.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica Residual
variable {I K : Type} [Fintype I] [DecidableEq I] {U : I → Type} {u : ∀ i, Bundle (U i)}
    {Γ Δ : Menu} (p : Packing u) (i : I)
    [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]

def entry (i : I) (x y : (∀ j, U j) → ℂ) (a b : U i) (z : ∀ j, U j) :=
  if z i = a then x z * y (Function.update z i b) else 0

def kernel (i : I) (x y : (∀ j, U j) → ℂ) : Sq (U i) :=
  of fun a b => ∑ z, entry i x y a b z

theorem kernel_eq (x y : p.ι → ℂ) :
    kernel i (x ∘ p.place) (y ∘ p.place) = p.row i x * closing p i y := by
  ext a b
  rw [kernel,of_apply,← Equiv.sum_comp (separate (u := u) i).symm,
    Fintype.sum_prod_type,Matrix.mul_apply]
  have e (c : U i) (w : (tailPack u i).ι) :
      entry i (x ∘ p.place) (y ∘ p.place) a b ((separate (u := u) i).symm (c,w)) =
        if c = a then p.row i x c w * closing p i y w b else 0 := by
    change entry i _ _ _ _ (putSite i c ((tailPack u i).place.symm w)) = _
    rw [entry,putSite_update,show putSite i c ((tailPack u i).place.symm w) i = c from
      by simp [putSite]]
    rfl
  simp only [e]
  rw [Fintype.sum_eq_single a]
  · simp
  intro c n
  exact Finset.sum_eq_zero fun w _ => ite_eq_right n

theorem kernel_trace (x y : (∀ j, U j) → ℂ) :
    (kernel i x y).trace = ∑ z, x z * y z := by
  rw [Matrix.trace]
  change (∑ a, ∑ z, entry i x y a a z) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_eq_single (z i)]
  · simp [entry]
  intro a n
  exact ite_eq_right (Ne.symm n)

end Holant.Layout.Tied

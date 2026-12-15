import Holant.AtomTransition
import Holant.AtomOrientation

/-! # Factoring a vertex in the coordinates of the projected walks -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}

variable (h : a.Stable n) {i : X} {t : Active y i}

def mate (p : a.LocalEnd n t) := (transition h p).choose

theorem distinct (p : a.LocalEnd n t) : (mate h p).1 ≠ p.1 := (transition h p).choose_spec.1

theorem step (p : a.LocalEnd n t) : Related (tip p) (flip (tip (mate h p))) :=
  (transition h p).choose_spec.2.1

theorem exchanges (p : a.LocalEnd n t) : BothWays (exchange p (mate h p)) :=
  (transition h p).choose_spec.2.2

theorem moves (p : a.LocalEnd n t) : BothWays (Moves (a.components n t) p (mate h p)) := by
  constructor
  · intro A
    obtain ⟨B,hb⟩ := (exchanges h p).left A
    exact ⟨B,exchange_moves A B hb⟩
  · intro B
    obtain ⟨A,ha⟩ := (exchanges h p).right B
    exact ⟨A,exchange_moves A B ha⟩

theorem mate_mate (p : a.LocalEnd n t) : mate h (mate h p) = p := by
  have he := (step h p).reverse
  rw [twice] at he
  exact partner_unique h (step h (mate h p)) he

def starts (t : Active y i) : Finset (a.LocalEnd n t) :=
  Finset.univ.filter (fun p => Forward h (tip p))

theorem mem_starts (p : a.LocalEnd n t) : p ∈ starts h t ↔ Forward h (tip p) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem matching (t : Active y i) : Matching (mate h) (starts h t) where
  flip := mate_mate h
  distinct p e := distinct h p (congrArg Sigma.fst e.symm)
  choose p := by
    rw [mem_starts,mem_starts,← forward_flip]
    exact ((step h p).forward h).symm

abbrev tuple (a : Analysis k R N y) (n : ℕ) {i : X} (t : Active y i) :=
  ∀ p : a.LocalEnd n t, a.dim n (key p)

def anchor (a : Analysis k R N y) (n : ℕ) {i : X} (t : Active y i) : a.tuple n t :=
  (Function.ne_iff.mp (a.components_ne n t)).choose

def coefficient (a : Analysis k R N y) (n : ℕ) {i : X} (t : Active y i) :=
  a.components n t (a.anchor n t)

theorem coefficient_ne (a : Analysis k R N y) (n : ℕ) {i : X} (t : Active y i) :
    a.coefficient n t ≠ 0 := (Function.ne_iff.mp (a.components_ne n t)).choose_spec

def pair (p : a.LocalEnd n t) :=
  pairAt (a.components n t) (a.anchor n t) p (mate h p)

theorem pair_nonsingular (p : a.LocalEnd n t) : NonsingularPair (pair h p) :=
  pairAt_nonsingular ((matching h t).distinct p) (a.coefficient_ne n t) (moves h p)

theorem factor_word (t : Active y i) (z : a.tuple n t) :
    a.components n t z = a.coefficient n t * ∏ p ∈ starts h t, pair h p (z p) (z (mate h p)) :=
  (matching h t).tensor_product z (a.coefficient_ne n t) (fun p _ => moves h p)

end Holant.Layout.Network.Analysis

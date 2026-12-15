import Holant.AtomEnds

/-! # Choosing one direction for each projected walk -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}

variable {d f : a.Darts n} {i : X} {t : Active y i}

theorem Related.name (h : a.Stable n) (e : Related d f) :
    (routes h).name f = (routes h).perm ((routes h).name d) :=
  Subtype.ext (funext ((halves h).shift e))

theorem reverse_name (h : a.Stable n) (d : a.Darts n) :
    (routes h).name (flip d) = (routes h).reverse ((routes h).name d) :=
  Subtype.ext (funext ((halves h).turn d))

theorem same_direction {h : a.Stable n} (e : (routes h).name d = (routes h).name f) :
    d.1.1 = f.1.1 :=
  congrFun (congrArg Subtype.val e) 0

theorem name_inj (h : a.Stable n) :
    Function.Injective (fun p : a.LocalEnd n t => (routes h).name (tip p)) := by
  intro p q e
  apply tip_injective
  exact (halves h).unique_sector (congrArg (fun j => here i j t) (tip_slot (same_direction e)))
    (congrArg Subtype.val e)

theorem present_inj {t : LiveChoice y} {h : a.Stable n} (p : Present t d) (q : Present t f)
    (e : (routes h).name d = (routes h).name f) : d = f :=
  (halves h).unique_sector (p.sector q (same_direction e)) (congrArg Subtype.val e)

theorem partner_unique (h : a.Stable n) {p q r : a.LocalEnd n t}
    (e : Related (tip p) (flip (tip q))) (g : Related (tip p) (flip (tip r))) : q = r := by
  have he := (e.name h).trans (g.name h).symm
  rw [reverse_name,reverse_name] at he
  exact name_inj h ((show Function.Involutive (routes h).reverse from
    (routes h).reverse_reverse).injective he)

def Forward (h : a.Stable n) (d : a.Darts n) :=
  (routes h).oriented (cycle (routes h).perm ((routes h).name d))

theorem forward_flip (h : a.Stable n) (d : a.Darts n) : Forward h (flip d) ↔ ¬Forward h d := by
  unfold Forward
  rw [reverse_name]
  exact (routes h).choose_direction (cycle (routes h).perm ((routes h).name d))

theorem Related.forward (h : a.Stable n) (e : Related d f) : Forward h f ↔ Forward h d := by
  have he : cycle (routes h).perm ((routes h).name f) =
      cycle (routes h).perm ((routes h).name d) :=
    (cycle_eq _ _ _).mpr ⟨1,by rw [zpow_one,e.name h]⟩
  unfold Forward
  rw [he]

end Holant.Layout.Network.Analysis

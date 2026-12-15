import Holant.GraphSystem
import Holant.PathIso

/-!
# The two local recurrences at consecutive directed sectors
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N}

abbrev Root (R : E → Edge) := Σ d : E × Bool, (R d.1).sectors.I
abbrev Space (x : Root R) := (R x.1.1).sectors.V x.2
abbrev back (x : Root R) : Root R := ⟨rev x.1,x.2⟩

omit [Fintype E] in
theorem back_back (x : Root R) : back (back x) = x := by
  rcases x with ⟨⟨e,b⟩,s⟩
  cases b <;> rfl



abbrev here (i : X) (j : (N i).I) (t : Active y i) : Root R :=
  ⟨toward R N i j,(N i).sector t.val j⟩

def motion (i : X) (j : (N i).I) (t : Active y i) (l : Neighbour j) :
    Link (Space (here i j t)) (Space (back (here i l.val t))) :=
  fun A B => Moves (row R N y i t.val) j l.val A Bᵀ

namespace Analysis
variable (a : Analysis k R N y)
abbrev future (x : Root R) (w : List (E × Bool)) : Actions (Space x) := a.paths.alg x.1 x.2 w
abbrev past (x : Root R) (w : List (E × Bool)) : Actions (Space x) := dual (a.future (back x) w)

theorem past_back (x : Root R) (w : List (E × Bool)) (M : Sq (Space x)) :
    a.past (back x) w M ↔ a.future x w Mᵀ := by
  rcases x with ⟨⟨e,b⟩,s⟩
  cases b <;> rfl

structure Pass (x z : Root R) (L : Link (Space x) (Space z)) : Prop where
  faithful : Faithful L
  straight : z.1 ≠ rev x.1
  next : ∀ w A, a.future x (z.1 :: w) A ↔ ∃ B, L A B ∧ a.future z w B
  prev : ∀ w B, a.past z (rev x.1 :: w) B ↔ ∃ A, L A B ∧ a.past x w A

theorem pass (i : X) (j : (N i).I) (t : Active y i) (l : Neighbour j) :
    a.Pass (here i j t) (back (here i l.val t)) (motion i j t l) := by
  refine ⟨?_,a.closed.no_back i j l,a.recurrence i j t l,?_⟩
  · have eq : motion i j t l = (a.minimum.enter a.regular i j t).link l :=
      funext fun _ => funext fun _ => propext (a.minimum.transfer a.regular i j t l _ _).symm
    rw [eq]
    exact move_faithful (R := (rowAt (row R N y i t.val) j)ᵀ) (a.minimum.enter a.regular i j t).full l
      ((a.minimum.enter a.regular i j t).sites l)
  · intro w B
    have e := a.recurrence i l.val t ⟨j,l.property.symm⟩ w Bᵀ
    have he : a.past (back (here i l.val t)) (rev (here i j t).1 :: w) B ↔
        a.future (here i l.val t) (rev (here i j t).1 :: w) Bᵀ := by
      exact a.past_back _ _ _
    refine he.trans (e.trans ?_)
    constructor
    · rintro ⟨A,h,u⟩
      exact ⟨Aᵀ,Eq.symm h,u⟩
    rintro ⟨A,h,u⟩
    exact ⟨Aᵀ,Eq.symm h,u⟩

end Analysis
end Holant.Layout.Network

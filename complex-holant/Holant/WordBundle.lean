import Holant.LoopTags
import Holant.SheetMoves

/-!
# An empty product uses existing wires

The empty product has only scalar multiples of the identity in its
closure. With entries in the coefficient field it already belongs to
the diagrams on the given bundle.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Replica
variable {Γ : Menu} {k : Subfield ℂ} {A : Type} {a : Bundle A}

/-- The empty-product side condition says exactly that every underlying
type occurs on the current list. A letter already ensures this. -/
theorem word_available [DecidableEq A] (w : Word A) (hw : ∀ t ∈ w, Has k Γ a t.1) :
    (w = [] → Has k Γ a 1) ↔ Live Γ a := by
  refine ⟨fun h => ?_,fun h _ => h.identity⟩
  cases w with
  | nil => exact (live_draw (h rfl)).left
  | cons t _ => exact (live_draw (hw t List.mem_cons_self)).left

theorem empty_word_scalar [Fintype A] [DecidableEq A] (i : A) {M : Sq A}
    (h : M ∈ wordClosure []) : M = M i i • (1 : Sq A) := by
  ext j l
  let c := entries (I := A)
  refine (PolyFn.var c (j,l)).equal
    ((PolyFn.var c (i,i)).mul (.const _ ((1 : Sq A) j l))) h ?_
  rintro _ ⟨z,X,hX,rfl⟩
  change X = 1 at hX
  subst X
  simp [c,entries]

theorem empty_word_draw [Fintype A] [DecidableEq A] {M : Sq A} (u : Live Γ a)
    (h : M ∈ wordClosure []) (m : Over k M) : Has k Γ a M := by
  let i := a.nonempty.some
  exact (empty_word_scalar i h).symm ▸ (HasMap.scale u.identity (m i i))

end Holant

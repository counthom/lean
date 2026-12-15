import Holant.SingletonWires

/-! # Preservation of the one-state condition under all six moves -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Replica OneState
variable {Γ Δ : Menu} {k : Subfield ℂ} {A B I : Type} {a : Bundle A}

namespace OneState
open Unfold

theorem code [Fintype A] [Fintype I] [Nonempty I] [Subsingleton I]
    (h : Subsingleton A) {d : Parts I} {q : I → Sq A} (e : Code d q) :
    Subsingleton (Left d) ∧ Subsingleton (Right d) := by
  let i := Classical.arbitrary I
  have l : pl d i = 1 := by
    ext x y
    simp [pl,diagonal,one_apply,Subsingleton.elim x.1 i]
  have r : pr d i = 1 := by
    ext x y
    simp [pr,diagonal,one_apply,Subsingleton.elim x.1 i]
  have u := e.image
  rw [Fintype.sum_eq_single i,l,r,one_kronecker_one] at u
  · have s : Subsingleton (Both d) := retract h u
    exact ⟨first s (Classical.arbitrary _),second s (Classical.arbitrary _)⟩
  exact fun j g => (g (Subsingleton.elim j i)).elim

theorem output [Fintype A] [Fintype I] [Nonempty I] [Subsingleton I]
    [Subsingleton A] {d : Parts I} {q : I → Sq A} (e : Code d q) (a : Bundle A) (n i j : ℕ) :
    (e.names a n i j).OneState := by
  obtain ⟨l,r⟩ := code (inferInstance : Subsingleton A) e
  intro t ht
  simp only [Code.names,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [arrow,control,tab] <;> infer_instance

end OneState

theorem Menu.OneState.append (h : Γ.OneState) (g : Δ.OneState) : (Γ ++ Δ).OneState :=
  fun _ m => (List.mem_append.mp m).elim (h _) (g _)

theorem Move.one_state (u : Move k Γ Δ) (h : Γ.OneState) : Δ.OneState := by
  cases u with
  | wiring Δ _ _ draw =>
    exact fun t m => live h (live_draw (draw t m))
  | coordinates v _ =>
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact h (Γ.get i) (List.get_mem _ i)
  | word a w hw empty M _ =>
    have := live h ((word_available w hw).mp empty)
    intro t ht
    rcases List.mem_cons.mp ht with rfl | m
    · simp only [arrow,tab]
      infer_instance
    exact h t m
  | image a n _ J L e g =>
    have b := gate h g
    have := retract b e
    refine Menu.OneState.append ?_ h
    intro t ht
    simp only [imageNames,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> simp only [arrow,tab] <;> infer_instance
  | sectors a _ _ q _ g Δ ho =>
    have b := first (gate h g) a.nonempty.some
    have := OneState.sectors q a.nonempty b
    exact Menu.OneState.append (fun t m => labels (ho t m)) h
  | unfold a n i j _ _ _ q d e _ g _ =>
    have b := first (gate h g) a.nonempty.some
    have := OneState.sectors q a.nonempty b
    exact Menu.OneState.append (output e a n i j) h

theorem Reach.one_state (u : Reach k Γ Δ) (h : Γ.OneState) : Δ.OneState := by
  induction u with
  | start => exact h
  | next _ m _ ih => exact m.one_state ih

end Holant

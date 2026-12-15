import Holant.WordBundle

/-!
# Available wires and one-dimensional lists

Even an empty product uses a bundle from the current list. As a check
on all six rules we show that a list on one state can never introduce
a wire with more than one state.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Replica
variable {Γ Δ : Menu} {k : Subfield ℂ} {A B I : Type} {a : Bundle A}

def Menu.OneState (Γ : Menu) := ∀ t ∈ Γ, Subsingleton t.ι

namespace OneState

theorem first (h : Subsingleton (A × B)) (b : B) : Subsingleton A :=
  ⟨fun i j => congrArg Prod.fst (h.elim (i,b) (j,b))⟩

theorem second (h : Subsingleton (A × B)) (a : A) : Subsingleton B :=
  ⟨fun i j => congrArg Prod.snd (h.elim (a,i) (a,j))⟩

theorem part (a : Bundle A) (h : Subsingleton A) {n : ℕ} (u : a.uses I n) :
    Subsingleton I := by
  induction a with
  | empty => contradiction
  | atom _ _ _ =>
    obtain ⟨rfl,_⟩ := u
    exact h
  | pair a b ha hb =>
    rcases u with u|u
    · exact ha (first h b.nonempty.some) u
    exact hb (second h a.nonempty.some) u

theorem live (h : Γ.OneState) (l : Live Γ a) : Subsingleton A := by
  induction a with
  | empty => infer_instance
  | atom I n s =>
    obtain ⟨t,m,u⟩ := l I n ⟨rfl,rfl⟩
    exact part t.slots (h t m) u
  | pair a b ha hb =>
    have := ha l.left
    have := hb l.right
    infer_instance

theorem gate (h : Γ.OneState) {X : Sq A} (g : Has k Γ a X) : Subsingleton A :=
  live h (live_draw g).left

theorem retract [Fintype A] [Fintype B] [DecidableEq B] (h : Subsingleton A)
    {L : Matrix B A ℂ} {J : Matrix A B ℂ} (e : L * J = 1) : Subsingleton B := by
  apply Fintype.card_le_one_iff_subsingleton.mp
  calc Fintype.card B = (L*J).rank := by rw [e,rank_one]
       _ ≤ L.rank := rank_mul_le_left _ _
       _ ≤ Fintype.card A := rank_le_card_width _
       _ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr h

theorem sectors [Fintype A] [Fintype I] (q : Sectors A I) (p : Nonempty A)
    (h : Subsingleton A) : Subsingleton I := by
  let z := p.some
  have nz (i) : q.proj i z z ≠ 0 := by
    intro e
    apply q.nonzero i
    ext x y
    rw [h.elim x z,h.elim y z]
    exact e
  constructor
  intro i j
  by_contra b
  have u := q.disjoint i j
  rw [ite_eq_right b] at u
  have g := congrArg (fun M => M z z) u
  rw [mul_apply,Fintype.sum_eq_single z] at g
  · exact mul_ne_zero (nz i) (nz j) g
  exact fun x ne => (ne (h.elim x z)).elim

theorem tuple [Subsingleton I] (n : ℕ) : Subsingleton (Tuple I n) := by
  induction n with
  | zero => change Subsingleton Unit; infer_instance
  | succ n ih => change Subsingleton (I × Tuple I n); infer_instance

theorem labels [Fintype I] [Nonempty I] [Subsingleton I] [Subsingleton A]
    {n : ℕ} {q : I → Sq A} {t : Table} (l : LabelOp n a q t) : Subsingleton t.ι := by
  cases l with
  | read => change Subsingleton (I × A × A); infer_instance
  | fix => exact ‹Subsingleton I›
  | equality m _ => exact tuple m

end OneState
end Holant

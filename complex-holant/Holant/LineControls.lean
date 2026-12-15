import Holant.TargetPair

/-!
# Restricting local tests to sectors that occur

Every matrix on a line is scalar. Thus the trace identities on line
spaces are independent of coverage, even at the second copy.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Replica Residual

variable {A B I J : Type} [Fintype A] [DecidableEq A]
    {k : Subfield ℂ} {Γ : Menu} {a : Bundle A}
    {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    {E : ∀ i, Matrix A (V i) ℂ}

omit [DecidableEq A] in
theorem Tower.line_trace (e : Fintype.card A = 1) (X Y : Sq A) : TraceLaw X Y := by
  obtain ⟨u,hu⟩ := Fintype.card_eq_one_iff.mp e
  have eq : Finset.univ = ({u} : Finset A) := by ext i; simp [hu i]
  simp [TraceLaw,Matrix.trace,diag_apply,eq,mul_apply,e]

theorem line_scalar (e : Fintype.card A = 1) (X : Sq A) : ∃ c : ℂ, X = c • (1 : Sq A) := by
  obtain ⟨u,hu⟩ := Fintype.card_eq_one_iff.mp e
  refine ⟨X u u,?_⟩
  ext i j
  rw [hu i,hu j]
  simp

omit [DecidableEq A] [∀ i, Nonempty (V i)] in
theorem ControlTest.lines (e : ∀ i, Fintype.card (V i) = 1) : ControlTest k Γ a E :=
  fun _ _ _ _ _ _ _ i _ _ => Tower.line_trace (e i) _ _

omit [DecidableEq A] [∀ i, Nonempty (V i)] in
theorem ControlTest.restrict (h : ControlTest k Γ a E) (f : J → I) (hf : Function.Surjective f) :
    ControlTest k Γ a (fun j => E (f j)) := by
  intro D B _ _ _ _ _ d J L F l c g j
  exact h d J L F l c (by intro i; obtain ⟨t,rfl⟩ := hf i; exact g t) (f j)

omit [DecidableEq A] [∀ i, Nonempty (V i)] in
theorem SlotControl.lines (h : SlotControl k Γ a E) {U : J → Type}
    [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] [∀ j, DecidableEq (U j)]
    {F : ∀ j, Matrix A (U j) ℂ} (e : ∀ j, Fintype.card (U j) = 1) (u : ∀ j, Frame (F j)) :
    SlotControl k Γ a F :=
  ⟨h.stable,h.first,h.second,ControlTest.lines e,
    ControlTest.lines (fun j => by simp [e]),u⟩

omit [DecidableEq A] [∀ i, Nonempty (V i)] in
theorem SlotControl.restrict (h : SlotControl k Γ a E) (f : J → I) (hf : Function.Surjective f) :
    SlotControl k Γ a (fun j => E (f j)) :=
  ⟨h.stable,h.first,h.second,ControlTest.restrict h.one f hf,ControlTest.restrict h.two f hf,fun j => h.frame (f j)⟩

end Holant

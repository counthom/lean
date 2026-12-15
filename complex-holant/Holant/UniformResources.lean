import Holant.UniformLimits

/-! # All graphs in the execution have bounded arity and linearly many edges -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {m n a b : ℕ}
open Compression Network Network.Faces

namespace UniformProgram
variable [DecidableEq X]
variable {p : UniformProgram k Γ ps ls d} {u : Diagram.Expansion k p.finish X}

set_option maxHeartbeats 1300000 in
theorem Runs.all_of_size (r : Runs k p D m u) {P : Diagram X → Prop}
    (l : ∀ F : Diagram X, Fintype.card F.E ≤ p.edgeFactor * Fintype.card D.E →
      (∀ j, F.arity j ≤ p.maxArity m) → P F) :
    r.Every P := by
  induction r with
  | @leaf _ _ _ _ _ s e D _ _ h a y t g w =>
    simp only [edgeFactor,maxArity,one_mul] at l
    exact ⟨l D le_rfl a,l (D.move y) le_rfl a⟩
  | @split _ _ _ _ _ _ _ _ _ _ s left right f next D m _ h a y t g z chosen legal growth call ih =>
    simp only [edgeFactor,maxArity] at l
    have e : Fintype.card D.E ≤ max 1 (next.edgeFactor * 2) * Fintype.card D.E :=
      Nat.le_mul_of_pos_left _ (Nat.zero_lt_one.trans_le (le_max_left _ _))
    have v j := (a j).trans (le_max_left m (next.maxArity (2*m)))
    refine ⟨l D e v,l (D.move y) e v,ih ?_⟩
    intro F w b
    refine l F (w.trans ?_) (fun i => (b i).trans (le_max_right _ _))
    apply le_trans (Nat.mul_le_mul_left next.edgeFactor growth.1)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (le_max_right _ _)
  | @measure _ _ _ _ _ _ _ _ _ _ N _ _ s positive len code batch bound inventory next D m h a y t g v chosen r f calls ih =>
    simp only [edgeFactor,maxArity] at l
    let B := max 1 (max (16 * N) (next.edgeFactor * 2))
    let c := Pairs.capacity batch.Kind m * m
    let V := max m (max (16 * N * m) (max c (next.maxArity (2 * c))))
    have e : Fintype.card D.E ≤ B * Fintype.card D.E :=
      Nat.le_mul_of_pos_left _ (Nat.zero_lt_one.trans_le (le_max_left _ _))
    have w (j) : D.arity j ≤ V := (a j).trans (le_max_left _ _)
    refine ⟨l D e w,l (D.move y) e w,Schedule.Placement.inspect r ?_ ?_,?_⟩
    · intro F z q
      rw [len] at z
      simp only [len] at q
      have n : 16 * N ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      have x : 16 * N * m ≤ V := (le_max_left _ _).trans (le_max_right _ _)
      exact l F (z.trans (Nat.mul_le_mul_right _ n)) (fun j => (q j).trans x)
    · intro F z q
      have x : c ≤ V := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact l F (z.trans e) (fun j => (q j).trans x)
    intro i
    apply ih i
    intro F z q
    have x : next.maxArity (2*c) ≤ V :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine l F (z.trans ?_) (fun j => (q j).trans x)
    apply le_trans (Nat.mul_le_mul_left next.edgeFactor
      (Schedule.Placement.child_edges r (r.traceIndex i)))
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _))

def Small (p : UniformProgram k Γ ps ls d) (n m : ℕ) (F : Diagram X) : Prop :=
  Fintype.card F.E ≤ p.edgeFactor * n ∧ ∀ j, F.arity j ≤ p.maxArity m

omit [DecidableEq X] in
theorem small_input (p : UniformProgram k Γ ps ls d) (D : Diagram X)
    (b : ∀ i, D.arity i ≤ m) : p.Small (Fintype.card D.E) m D := by
  have g : 0 < p.edgeFactor := by
    cases p <;> simp [edgeFactor]
  have h : m ≤ p.maxArity m := by
    cases p <;> simp [maxArity]
  exact ⟨Nat.le_mul_of_pos_left _ g,fun i => (b i).trans h⟩

theorem Runs.bounded (r : Runs k p D m u) :
    r.Every (p.Small (Fintype.card D.E) m) :=
  r.all_of_size (fun _ a b => ⟨a,b⟩)

end UniformProgram
end Holant.Tower

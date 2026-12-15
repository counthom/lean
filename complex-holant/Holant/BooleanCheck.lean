import Holant.BooleanProgram

/-!
# Ternary equality and one binary table used together

Two occurrences of equality leave a pair of boundary legs
at each end of the binary table. This produces the diagonal
gate by wiring alone, with no free unary signatures.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant.Examples
open Classical

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

def equality (I : Type) : Signature I :=
  ⟨3,fun i => trip (i.1,i.2.1,i.2.2.1)⟩

def binary (M : Sq I) : Signature I := ⟨2,fun i => M i.1 i.2.1⟩

def coupled (M : Sq I) : Sq (I × I) :=
  diagonal (fun i => M i.1 i.2)

variable {F : Finset (Signature I)}

omit [DecidableEq I] in
theorem equality_draw (h : equality I ∈ F) :
    let a := Bundle.atom I 0 true
    Draw (Signature.coefficients F) (Signature.initial F) (a ⊙ₕ a.dual ⊙ₕ a.dual) trip := by
  let a := Bundle.atom I 0 true
  let s : Fin 3 → Bool := ![true,false,false]
  let x := fun i : Tuple I 3 => trip (i.1,i.2.1,i.2.2.1)
  have t : Draw (Signature.coefficients F) (Signature.initial F)
      (a ⊙ₕ a.dual ⊙ₕ a.dual ⊙ₕ .empty) x :=
    .named (Signature.mem_initial h s)
  exact Draw.perm ((Bundle.Perm.refl a).prod
    ((Bundle.Perm.refl a.dual).prod (Bundle.Perm.unit a.dual))) t

omit [DecidableEq I] in
theorem binary_draw {M : Sq I} (h : binary M ∈ F) :
    let a := Bundle.atom I 0 true
    Draw (Signature.coefficients F) (Signature.initial F) (a ⊙ₕ a) (fun i => M i.1 i.2) := by
  let a := Bundle.atom I 0 true
  let x := fun i : Tuple I 2 => M i.1 i.2.1
  have t : Draw (Signature.coefficients F) (Signature.initial F) (a ⊙ₕ a ⊙ₕ .empty) x :=
    .named (Signature.mem_initial h (fun _ => true))
  exact Draw.perm ((Bundle.Perm.refl a).prod (Bundle.Perm.unit a)) t

theorem joint_gate {M : Sq I} (e : equality I ∈ F) (m : binary M ∈ F) :
    let a := Bundle.atom I 0 true
    Has (Signature.coefficients F) (Signature.initial F) (a ⊙ₕ a) (coupled M) := by
  let a := Bundle.atom I 0 true
  have c := Draw.perm (Bundle.Perm.assoc a a.dual a.dual).symm (equality_draw e)
  have t := Draw.applyRight (a := a ⊙ₕ a) (Draw.interchange (c.pair c)) (binary_draw m)
  apply (Draw.interchange t).without_change
  rintro ⟨⟨i,j⟩,⟨u,v⟩⟩
  by_cases b : i = u <;> by_cases d : j = v <;>
    simp [Fintype.sum_prod_type,trip,b,d,coupled,diagonal]

omit [Nonempty I] in
theorem coupled_rank (M : Sq I) : (gateFlattening (coupled M)).rank = M.rank := by
  let E : Matrix (I × I) I ℂ := Matrix.of fun i j => if i = (j,j) then 1 else 0
  have h : gateFlattening (coupled M) = E * M * Eᵀ := by
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases b : i = u <;> by_cases d : j = v <;>
      simp [gateFlattening,coupled,diagonal,E,mul_apply,ite_and,b,d,Ne.symm]
  have g : (gateFlattening (coupled M)).submatrix (fun i => (i,i)) (fun j => (j,j)) = M := by
    ext i j
    simp [gateFlattening,coupled,diagonal]
  apply le_antisymm
  · rw [h]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  exact (congrArg Matrix.rank g.symm).le.trans (rank_submatrix_le _ _ _)

theorem detected {M : Sq I} (e : equality I ∈ F) (m : binary M ∈ F)
    (pos : ∀ i j, 0 < M i j) (high : 1 < M.rank) :
    RankObstruction (Signature.coefficients F) (Signature.initial F) := by
  let h := Reach.start (Signature.initial_over (Signature.entries_mem F))
  obtain ⟨σ,t⟩ := h.gate (joint_gate e m)
  let a := (Bundle.atom I 0 true).rename σ
  exact ⟨I,I,inferInstance,a,a,coupled M,t,posDef_diagonal_iff.mpr (fun _ => pos _ _),
    high.trans_eq (coupled_rank M).symm⟩

def table : Sq Bool := Matrix.of fun i j => if i ∧ j then 2 else 1

theorem table_rank : table.rank = 2 := by
  let R : Sq Bool := Matrix.of fun i j => if i = j then (if i then 1 else 2) else -1
  have g : table * R = 1 := by
    ext i j
    cases i <;> cases j <;> norm_num [mul_apply,table,R,Fintype.sum_bool,one_apply]
  have u : Fintype.card Bool ≤ table.rank := by
    simpa only [g,rank_one] using rank_mul_le_left table R
  exact le_antisymm ((rank_le_card_width table).trans_eq Fintype.card_bool)
    (Fintype.card_bool.symm.le.trans u)

theorem example_gate (F : Finset (Signature Bool)) (e : equality Bool ∈ F) (m : binary table ∈ F) :
    RankObstruction (Signature.coefficients F) (Signature.initial F) := by
  apply detected e m
  · intro i j
    cases i <;> cases j <;> norm_num [table]
  rw [table_rank]
  decide

theorem excludes_both (F : Finset (Signature Bool)) (e : equality Bool ∈ F) (m : binary table ∈ F) :
    ¬FinalBlocks (Signature.coefficients F) (Signature.initial F) ∧
    ¬FinalTriangles (Signature.coefficients F) (Signature.initial F) :=
  ⟨fun g => (finite_domain_holant F).1.mpr g (example_gate F e m),
   fun g => (finite_domain_holant F).2.1.mpr g (example_gate F e m)⟩

def pairSet : Finset (Signature Bool) := {equality Bool,binary table}

theorem pair_witness :
    RankObstruction (Signature.coefficients pairSet) (Signature.initial pairSet) :=
  example_gate pairSet (by simp [pairSet]) (by simp [pairSet])

end Holant.Examples

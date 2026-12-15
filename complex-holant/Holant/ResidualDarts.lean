import Holant.ResidualAcross

/-!
# Flattening the factors at all sites

Write the tensor in the product of the chosen unitary frames. Moving an
operator between two physical sites now moves a single matrix between
the corresponding two factor indices.
-/

namespace Holant.Residual
open Matrix Measurement Classical Function
noncomputable section

variable {I : Type} {J V : I → Type} {D : ∀ i, J i → Type}

abbrev AtEnd (D : ∀ i, J i → Type) (z : Σ i, J i) := D z.1 z.2
abbrev EndTuple (D : ∀ i, J i → Type) := ∀ z, AtEnd D z

def nest (x : EndTuple D) : ∀ i j, D i j := fun i j => x ⟨i, j⟩

def expand (v : (∀ i j, D i j) → ℂ) : EndTuple D → ℂ := fun x => v (nest x)

variable [DecidableEq I] [∀ i, DecidableEq (J i)]

theorem nest_update (x : EndTuple D) (i : I) (j : J i) (a : D i j) :
    nest (update x ⟨i, j⟩ a) = update (nest x) i (update (nest x i) j a) := by
  funext k l
  by_cases hk : k = i
  · subst k
    by_cases hl : l = j
    · subst l; simp [nest]
    · simp [nest, hl]
  · simp [nest, hk]

variable [Fintype I] [∀ i, Fintype (J i)] [∀ i j, Fintype (D i j)]

theorem nested_action (v : (∀ i j, D i j) → ℂ) (i : I) (j : J i) (M : Sq (D i j))
    (x : EndTuple D) : (axis ⟨i, j⟩ M *ᵥ expand v) x = (axis i (axis j M) *ᵥ v) (nest x) := by
  rw [axis_action, axis_action]
  change _ = (axis j M *ᵥ (fun w => v (update (nest x) i w))) (nest x i)
  rw [axis_action]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun y => M (nest x i j) a * v y)
    (nest_update x i j a)

theorem expand_moves {v : (∀ i j, D i j) → ℂ} {i k : I} {j : J i} {l : J k}
    {M : Sq (D i j)} {N : Sq (D k l)} (h : Moves v i k (axis j M) (axis l N)) :
    Moves (expand v) ⟨i, j⟩ ⟨k, l⟩ M N := by
  funext x
  rw [nested_action, nested_action]
  exact congrFun h _

variable [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i j, DecidableEq (D i j)]
  {T : ∀ i j, TraceEmbedding (D i j) (V i)}
  (U : ∀ i, TensorFrame (T i))

def entries (v : (∀ i, V i) → ℂ) := expand ((across (fun i => (U i).cols))ᴴ *ᵥ v)

omit [∀ i j, DecidableEq (D i j)] in
theorem recover_entries (v : (∀ i, V i) → ℂ) :
    across (fun i => (U i).cols) *ᵥ
      (fun z => entries U v (fun p => z p.1 p.2)) = v := by
  change across (fun i => (U i).cols) *ᵥ ((across (fun i => (U i).cols))ᴴ *ᵥ v) = v
  rw [mulVec_mulVec, across_full (fun i => (U i).full), one_mulVec]

omit [∀ i j, DecidableEq (D i j)] in
theorem entries_ne {v : (∀ i, V i) → ℂ} (hv : v ≠ 0) : entries U v ≠ 0 := by
  intro he
  have hh := recover_entries U v
  rw [he] at hh
  exact hv (by rw [← hh]; exact Matrix.mulVec_zero _)

theorem entries_moves {v : (∀ i, V i) → ℂ} {i k : I} {j : J i} {l : J k}
    {M : Sq (D i j)} {N : Sq (D k l)}
    (h : Moves v i k ((T i j).repr M) ((T k l).repr N)) :
    Moves (entries U v) ⟨i, j⟩ ⟨k, l⟩ M N :=
  expand_moves (moves_across (L := fun i => (U i).cols) (fun i => (U i).frame)
    (fun i => (U i).full) ((U i).axes j M) ((U k).axes l N) h)

end
end Holant.Residual

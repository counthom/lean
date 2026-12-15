import Holant.ResidualPassage

/-!
# Transfer equations of an open tensor

Fix two sets of slots and flatten the rest as a single auxiliary index.
The first set is in dual coordinates, so a transfer is an intertwining
equation between a matrix on each set. In tensor coordinates the action
on the first set is transposed. The equations are regular whenever the
tensor is regular, including at a possible orbit limit.
-/

namespace Holant.Residual.Detector
open Matrix Module Classical Polynomial
noncomputable section

variable {K I W U D : Type} [Field K] {s : Set K} {z : K}

namespace Flat

/-- A slice of a tensor, from the incoming to the outgoing slots. -/
def slice (F : Matrix U (W × I) K) (i : I) : Matrix U W K :=
  Matrix.of fun u w => F u (w,i)

def entries (X : Matrix W W K) (p : W × W) := X p.1 p.2
def square (x : W × W → K) : Matrix W W K := Matrix.of fun i j => x (i,j)

omit [Field K] in
@[simp] theorem entries_square (x : W × W → K) : entries (square x) = x := rfl
omit [Field K] in
@[simp] theorem square_entries (X : Matrix W W K) : square (entries X) = X := rfl

variable [DecidableEq W] [DecidableEq U]

def incoming {R : Type} [Zero R] (F : Matrix U (W × I) R) :
    Matrix (U × W × I) (W × W) R :=
  Matrix.of fun x y => if y.2 = x.2.1 then F x.1 (y.1,x.2.2) else 0

def outgoing {R : Type} [Zero R] (F : Matrix U (W × I) R) :
    Matrix (U × W × I) (U × U) R :=
  Matrix.of fun x y => if y.1 = x.1 then F y.2 x.2 else 0

def equations {R : Type} [Ring R] (F : Matrix U (W × I) R) :
    Matrix (U × W × I) ((W × W) ⊕ (U × U)) R := (incoming F).fromCols (-outgoing F)

variable {F : K → Matrix U (W × I) K}

omit [DecidableEq U] in
theorem regular_in (h : Regular s z F) : Regular s z (fun t => incoming (F t)) := by
  obtain ⟨P,u,hu,hp⟩ := h
  refine ⟨incoming P,u,hu,fun t ht => Matrix.ext ?_⟩
  intro x y
  by_cases he : y.2 = x.2.1
  · simpa only [atPoint_apply, incoming, Matrix.of_apply, he, ite_true, Matrix.smul_apply] using
      congrArg (fun M => M x.1 (y.1,x.2.2)) (hp t ht)
  · simp [atPoint_apply, incoming, he]

omit [DecidableEq W] in
theorem regular_out (h : Regular s z F) : Regular s z (fun t => outgoing (F t)) := by
  obtain ⟨P,u,hu,hp⟩ := h
  refine ⟨outgoing P,u,hu,fun t ht => Matrix.ext ?_⟩
  intro x y
  by_cases he : y.1 = x.1
  · simpa only [atPoint_apply, outgoing, Matrix.of_apply, he, ite_true, Matrix.smul_apply] using
      congrArg (fun M => M y.2 x.2) (hp t ht)
  · simp [atPoint_apply, outgoing, he]

theorem regular_system (h : Regular s z F) : Regular s z (fun t => equations (F t)) := by
  obtain ⟨P,u,hu,hp⟩ := h
  refine ⟨equations P,u,hu,fun t ht => Matrix.ext ?_⟩
  rintro x (y|y)
  · have hh := congrArg (fun M => M x.1 (y.1,x.2.2)) (hp t ht)
    by_cases he : y.2 = x.2.1 <;> simp [atPoint_apply, equations, incoming, he] at hh ⊢
    exact hh
  · have hh := congrArg (fun M => M y.2 x.2) (hp t ht)
    by_cases he : y.1 = x.1 <;> simp [atPoint_apply, equations, outgoing, he] at hh ⊢
    exact hh

variable [Fintype W] [Fintype U]

section Fixed
variable (G : Matrix U (W × I) K)

omit [DecidableEq U] [Fintype U] in
theorem in_apply (X : Matrix W W K) (w u i) :
    (incoming G *ᵥ entries X) (u,w,i) = (slice G i * X) u w := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, incoming, entries, mul_apply, slice]

omit [DecidableEq W] [Fintype W] in
theorem out_apply (Y : Matrix U U K) (w u i) :
    (outgoing G *ᵥ entries Y) (u,w,i) = (Y * slice G i) u w := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, outgoing, entries, mul_apply, slice,
    mul_comm]

theorem transfer (X : Matrix W W K) (Y : Matrix U U K) :
    outgoing G *ᵥ entries Y = incoming G *ᵥ entries X ↔
      ∀ i, Y * slice G i = slice G i * X := by
  constructor
  · intro h i
    ext u w
    rw [← out_apply, ← in_apply, h]
  · intro h
    funext ⟨u,w,i⟩
    rw [out_apply, in_apply, h]

def solutions := LinearMap.ker (equations G).mulVecLin

def project : Matrix (W × W) ((W × W) ⊕ (U × U)) K :=
  Matrix.fromCols 1 0

def space := Submodule.map (project (U := U)).mulVecLin (solutions G)

theorem mem_solutions (v) : v ∈ solutions G ↔
    ∀ i, square (v ∘ Sum.inr) * slice G i = slice G i * square (v ∘ Sum.inl) := by
  rw [← transfer, entries_square, entries_square]
  rw [solutions, LinearMap.mem_ker, mulVecLin_apply, equations, fromCols_mulVec,
    neg_mulVec, ← sub_eq_add_neg, sub_eq_zero, eq_comm]

theorem mem_space (x) : x ∈ space G ↔ ∃ Y, ∀ i, Y * slice G i = slice G i * square x := by
  change (∃ v, v ∈ solutions G ∧ _ = x) ↔ _
  simp only [mem_solutions, mulVecLin_apply, project, fromCols_mulVec,
    one_mulVec, zero_mulVec, add_zero]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,hv⟩
  · rintro ⟨Y,hY⟩
    exact ⟨Sum.elim x (entries Y), hY, rfl⟩

end Fixed

theorem passage [Fintype D] [DecidableEq D] [Fintype I]
    {A : K → Realization D W K} {B : K → Realization D U K}
    {M : K → (Matrix D D K)ˣ}
    (h : Regular s z F) (ha : RegularSpace s z (fun t => (A t).space))
    (hb : RegularSpace s z (fun t => (B t).space))
    (he : ∀ t ∈ insert z s, ∀ X Y,
      (∀ i, (B t).repr Y * slice (F t) i = slice (F t) i * (A t).repr X) ↔
      Y = (M t).val * X * (M t).inv) : Passage s z A B M := by
  apply Passage.of_equations ha hb (regular_out h) (regular_in h)
  exact fun t ht X Y => (transfer _ ((A t).repr X) ((B t).repr Y)).trans (he t ht X Y)

theorem constant_rank [Fintype I] (h : Regular s z F)
    (hk : ∀ t ∈ s, finrank K (solutions (F t)) = finrank K (solutions (F z)))
    (hp : ∀ t ∈ s, finrank K (space (F t)) = finrank K (space (F z))) :
    ∃ B : Set K, B.Finite ∧ RegularSpace (s \ B) z (fun t => space (F t)) := by
  obtain ⟨B,hb,hk'⟩ := RegularSpace.of_kernel (regular_system h)
    (fun t _ => (rfl : _ = solutions (F t))) hk
  obtain ⟨C,hc,hp'⟩ := hk'.image (Regular.constant _ _ (project (U := U)))
    (fun t ht => hp t ht.1)
  exact ⟨B ∪ C,hb.union hc,hp'.shrink (by intro t ht; exact ⟨⟨ht.1,fun h => ht.2 (.inl h)⟩,
    fun h => ht.2 (.inr h)⟩)⟩

end Flat
end
end Holant.Residual.Detector

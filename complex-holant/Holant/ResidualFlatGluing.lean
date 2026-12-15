import Holant.ResidualLimitTransport

/-!
# The shared algebra on a joined tree over a general field

The common wire carries opposite coordinates on the two trees. Slice
their open tensors at all other slots. A movement between two selected
frontiers of the joined tree factors uniquely through the wire. This
identifies the joined transferable algebra with the intersection of
the two one-sided algebras. The argument uses only rank and matrix
multiplication.
-/

namespace Holant.Residual.Detector
open Matrix Module Classical
noncomputable section

variable {K I J W U V D : Type} [Field K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]

section Correspondence

/-- A multiplicative linear graph on two subspaces in square matrix
coordinates. The graph need only be total on the stated subspaces. -/
structure Link (P : Submodule K (U × U → K)) (Q : Submodule K (W × W → K))
    (r : Matrix U U K → Matrix W W K → Prop) : Prop where
  left : ∀ X, Flat.entries X ∈ P → ∃ Y, Flat.entries Y ∈ Q ∧ r X Y
  right : ∀ Y, Flat.entries Y ∈ Q → ∃ X, Flat.entries X ∈ P ∧ r X Y
  unique : ∀ {X Y Z}, r X Y → r X Z → Y = Z
  faithful : ∀ {X Y Z}, r X Z → r Y Z → X = Y
  add : ∀ {X Y X' Y'}, r X Y → r X' Y' → r (X + X') (Y + Y')
  scale : ∀ {X Y}, r X Y → ∀ c : K, r (c • X) (c • Y)
  mul : ∀ {X Y X' Y'}, r X Y → r X' Y' → r (X * X') (Y * Y')

namespace Link
variable {P : Submodule K (U × U → K)} {Q : Submodule K (W × W → K)}
  {r : Matrix U U K → Matrix W W K → Prop}

omit [DecidableEq W] [DecidableEq U] in
theorem symm (h : Link P Q r) : Link Q P (fun Y X => r X Y) :=
  ⟨h.right,h.left,h.faithful,h.unique,h.add,h.scale,h.mul⟩

omit [DecidableEq W] [DecidableEq U] in
theorem copy [Fintype D] (h : Link P Q r) (A : Realization D U K) (hp : A.space = P) :
    ∃ B : Realization D W K, B.space = Q ∧ ∀ X, r (A.repr X) (B.repr X) := by
  have ha (X) : Flat.entries (A.repr X) ∈ P := by
    rw [← hp]; exact ⟨X,rfl⟩
  choose T hT using fun X => h.left _ (ha X)
  let f : Matrix D D K →ₗ[K] Matrix W W K :=
    { toFun := T
      map_add' := fun X Y => h.unique (hT _).2 (by
        rw [map_add]; exact h.add (hT X).2 (hT Y).2)
      map_smul' := fun c X => h.unique (hT _).2 (by
        rw [map_smul]; exact h.scale (hT X).2 c) }
  let B : Realization D W K :=
    { repr := f
      injective := fun X Y he => A.injective (h.faithful (hT X).2 (by
        change T X = T Y at he
        rw [he]
        exact (hT Y).2))
      mul := fun X Y => h.unique (hT _).2 (by
        rw [A.mul]; exact h.mul (hT X).2 (hT Y).2) }
  refine ⟨B,le_antisymm ?_ ?_,fun X => (hT X).2⟩
  · rintro _ ⟨X,rfl⟩
    exact (hT X).1
  · intro y hy
    obtain ⟨X,hx,he⟩ := h.right (Flat.square y) hy
    rw [← hp] at hx
    obtain ⟨Z,hZ⟩ := hx
    have hh : A.repr Z = X := Matrix.ext fun i j => congrFun hZ (i,j)
    rw [← hh] at he
    exact ⟨Z,congrArg Flat.entries (h.unique (hT Z).2 he)⟩

end Link
end Correspondence

namespace Flat

variable [Fintype I] [Fintype J] [Fintype V] [DecidableEq V]

/-- G and F expose W on opposite sides and U,V as selected frontier slots. -/
def join (F : Matrix U (W × I) K) (G : Matrix V (W × J) K) : Matrix V (U × I × J) K :=
  Matrix.of fun v p => (slice G p.2.2 * (slice F p.2.1)ᵀ) v p.1

def across (F : Matrix U (W × I) K) (G : Matrix V (W × J) K) :=
  space G ⊓ Submodule.map flip (space F)

def matching (F : Matrix U (W × I) K) (X : Matrix U U K) (Z : Matrix W W K) :=
  ∀ i, Z * (slice F i)ᵀ = (slice F i)ᵀ * X

variable {F : Matrix U (W × I) K} {G : Matrix V (W × J) K}

omit [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V] [Fintype I] [Fintype J]
    [DecidableEq W] in
theorem slice_join (i j) : slice (join F G) (i,j) = slice G j * (slice F i)ᵀ := rfl

omit [DecidableEq U] in
theorem FullInput.split (h : FullInput F) :
    ∃ R : I → Matrix U W K, ∑ i, (slice F i)ᵀ * R i = 1 := by
  let L : Matrix (U × I) W K := Matrix.of fun p w => F p.1 (w,p.2)
  have hi : Function.Injective L.mulVec := by
    intro x y he
    apply sub_eq_zero.mp
    apply h
    intro i
    have hh : L *ᵥ (x-y) = 0 := by rw [mulVec_sub,he,sub_self]
    exact funext fun u => congrFun hh (u,i)
  obtain ⟨T,ht⟩ := Regular.left_inverse hi
  refine ⟨fun i => Matrix.of fun u w => T w (u,i), ?_⟩
  ext w z
  have he := congrArg (fun M => M z w) ht
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,L,Matrix.of_apply] at he
  rw [Finset.sum_comm] at he
  simp only [Matrix.sum_apply,Matrix.mul_apply,transpose_apply,slice,Matrix.of_apply]
  rw [← Matrix.transpose_one,transpose_apply]
  simpa only [mul_comm] using he

omit [DecidableEq W] [DecidableEq U] [Fintype I] in
theorem matching.unique {X : Matrix U U K} {Y Z : Matrix W W K} (h : FullInput F)
    (hy : matching F X Y) (hz : matching F X Z) : Y = Z := by
  apply Matrix.transpose_injective
  apply sub_eq_zero.mp
  apply FullInput.cancel F h
  intro i
  have he := congrArg Matrix.transpose ((hy i).trans (hz i).symm)
  rw [transpose_mul,transpose_mul,transpose_transpose] at he
  rw [Matrix.mul_sub,he,sub_self]

omit [DecidableEq W] in
theorem matching.faithful {X Y : Matrix U U K} {Z : Matrix W W K}
    (h : Function.Surjective F.mulVec) (hx : matching F X Z) (hy : matching F Y Z) : X = Y := by
  apply Matrix.transpose_injective
  apply Flat.unique h
  intro i
  have he := congrArg Matrix.transpose ((hx i).symm.trans (hy i))
  rwa [transpose_mul,transpose_mul,transpose_transpose] at he

omit [Fintype I] [Fintype J] in
theorem across_iff (Z : Matrix W W K) :
    entries Z ∈ across F G ↔ (∃ X, matching F X Z) ∧
      ∃ Y, ∀ j, Y * slice G j = slice G j * Z := by
  rw [across,Submodule.mem_inf,mem_space,square_entries,and_comm]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨x,hx,he⟩
    have hh : x = entries Zᵀ := flip_injective (by rw [he,flip_apply,transpose_transpose])
    change x ∈ space F at hx
    rw [hh,mem_space,square_entries] at hx
    obtain ⟨X,hX⟩ := hx
    refine ⟨Xᵀ,fun i => ?_⟩
    have he := congrArg Matrix.transpose (hX i).symm
    rwa [transpose_mul,transpose_mul,transpose_transpose] at he
  · rintro ⟨X,hX⟩
    refine ⟨entries Zᵀ,(mem_space _ _).mpr ⟨Xᵀ,fun i => ?_⟩,by rw [flip_apply,transpose_transpose]⟩
    have he := congrArg Matrix.transpose (hX i).symm
    rw [transpose_mul,transpose_mul,transpose_transpose] at he
    exact he

omit [Fintype I] [Fintype J] [DecidableEq W] in
theorem across_joined {X Z} (h : matching F X Z)
    (hg : ∃ Y, ∀ j, Y * slice G j = slice G j * Z) : entries X ∈ space (join F G) := by
  obtain ⟨Y,hY⟩ := hg
  rw [mem_space,square_entries]
  refine ⟨Y,fun ⟨i,j⟩ => ?_⟩
  rw [slice_join,← Matrix.mul_assoc,hY,Matrix.mul_assoc,h,Matrix.mul_assoc]

omit [Fintype J] in
theorem joined_across (hf : FullInput F) (hg : FullInput G)
    {X} (hx : entries X ∈ space (join F G)) :
    ∃ Z, entries Z ∈ across F G ∧ matching F X Z := by
  rw [mem_space,square_entries] at hx
  obtain ⟨Y,hY⟩ := hx
  obtain ⟨R,hR⟩ := hf.split
  let Z := ∑ i, (slice F i)ᵀ * X * R i
  have hZ (j) : Y * slice G j = slice G j * Z := by
    rw [← Matrix.mul_one (Y * slice G j),← hR,Matrix.mul_sum]
    unfold Z
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := hY (i,j)
    rw [slice_join,← Matrix.mul_assoc] at he
    rw [← Matrix.mul_assoc,he]
    simp only [Matrix.mul_assoc]
  have hm : matching F X Z := by
    intro i
    apply sub_eq_zero.mp
    apply FullInput.cancel G hg
    intro j
    have he := hY (i,j)
    rw [slice_join,← Matrix.mul_assoc,hZ,Matrix.mul_assoc,Matrix.mul_assoc] at he
    rw [Matrix.mul_sub,he,sub_self]
  exact ⟨Z,(across_iff _).mpr ⟨⟨X,hm⟩,Y,hZ⟩,hm⟩

omit [Fintype J] in
theorem link_join (hf : FullInput F) (hg : FullInput G) (hs : Function.Surjective F.mulVec) :
    Link (space (join F G)) (across F G) (matching F) where
  left _ := joined_across hf hg
  right Z hz := by
    obtain ⟨⟨X,hX⟩,hY⟩ := (across_iff _).mp hz
    exact ⟨X,across_joined hX hY,hX⟩
  unique := matching.unique hf
  faithful := matching.faithful hs
  add h k i := by rw [Matrix.add_mul,Matrix.mul_add,h,k]
  scale h c i := by rw [Matrix.smul_mul,Matrix.mul_smul,h]
  mul h k i := by rw [Matrix.mul_assoc,k,← Matrix.mul_assoc,h,Matrix.mul_assoc]

variable [Fintype D]

/-- An orbit change on the slots conjugates the first projection.
In particular its matrix-algebra structure persists. -/
theorem Orbit.copy [DecidableEq I] {F' : Matrix U (W × I) K} (h : Orbit F F')
    (A : Realization D W K) (hp : A.space = space F) :
    ∃ B : Realization D W K, B.space = space F' := by
  have hr := h.ranks.2
  obtain ⟨M,N,T,he⟩ := h
  let B : Realization D W K :=
    { repr := (sandwich M.val M.inv).comp A.repr
      injective := fun X Y h => A.faithful (rebase_inj M (congrArg entries h))
      mul := fun X Y => by
        change M.val * A.repr (X * Y) * M.inv =
          M.val * A.repr X * M.inv * (M.val * A.repr Y * M.inv)
        rw [A.mul, Matrix.mul_assoc _ M.inv, ← Matrix.mul_assoc M.inv, ← Matrix.mul_assoc M.inv,
          M.inv_val, Matrix.one_mul]
        simp only [Matrix.mul_assoc] }
  refine ⟨B,Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rintro _ ⟨X,rfl⟩
    have hh : entries (A.repr X) ∈ space F := by rw [← hp]; exact ⟨X,rfl⟩
    rw [mem_space,square_entries] at hh
    obtain ⟨Y,hY⟩ := hh
    refine (mem_space _ _).mpr ⟨N.val * Y * N.inv,fun i => ?_⟩
    change N.val * Y * N.inv * slice F' i = slice F' i * (M.val * A.repr X * M.inv)
    have hm : Y * (∑ j, T.val i j • slice F j) =
        (∑ j, T.val i j • slice F j) * A.repr X := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hY]
    rw [he, Matrix.mul_assoc _ N.inv, ← Matrix.mul_assoc N.inv, ← Matrix.mul_assoc N.inv,
      N.inv_val, Matrix.one_mul, Matrix.mul_assoc M.val (A.repr X), ← Matrix.mul_assoc _ M.val,
      Matrix.mul_assoc _ M.inv, M.inv_val, Matrix.mul_one, Matrix.mul_assoc _ Y,
      ← Matrix.mul_assoc Y,hm]
    simp only [Matrix.mul_assoc]
  · rw [← hr, ← hp, A.dimension, B.dimension]

/-- Move a concrete matrix algebra across a joined-tree orbit, then
identify it with the intersection on the new wire. -/
theorem copy_across [DecidableEq I] [DecidableEq J]
    {F' : Matrix U (W × I) K} {G' : Matrix V (W × J) K}
    (hf : FullInput F) (hg : FullInput G) (hs : Function.Surjective F.mulVec)
    (hf' : FullInput F') (hg' : FullInput G') (hs' : Function.Surjective F'.mulVec)
    (ho : Orbit (join F G) (join F' G')) (A : Realization D W K) (ha : A.space = across F G) :
    ∃ B : Realization D W K, B.space = across F' G' := by
  obtain ⟨C,hC,_⟩ := (link_join hf hg hs).symm.copy A ha
  obtain ⟨C',hC'⟩ := ho.copy C hC
  obtain ⟨B,hB,_⟩ := (link_join hf' hg' hs').copy C' hC'
  exact ⟨B,hB⟩

variable [DecidableEq I] {F' : Matrix U (W × I) K}

theorem Orbit.fullInput (h : Orbit F F') (hf : FullInput F) : FullInput F' := by
  obtain ⟨M,N,T,he⟩ := h.symm
  intro x hx
  have hh : M.val *ᵥ x = 0 := by
    apply hf
    intro i
    rw [he,mulVec_mulVec,Matrix.mul_assoc _ M.inv,M.inv_val,Matrix.mul_one,← mulVec_mulVec]
    simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,hx,smul_zero,Finset.sum_const_zero,mulVec_zero]
  rw [← one_mulVec x,← M.inv_val,← mulVec_mulVec,hh,mulVec_zero]

theorem Orbit.fullOutput (h : Orbit F F') (hf : Function.Surjective F.mulVec) :
    Function.Surjective F'.mulVec := by
  obtain ⟨M,N,T,he⟩ := h.symm
  let P : Matrix (W × I) (W × I) K := Matrix.of fun y x => T.val x.2 y.2 * M.inv y.1 x.1
  have hh : N.inv * F = F' * P := by
    ext u x
    change (N.inv * slice F x.2) u x.1 = _
    rw [he,← Matrix.mul_assoc N.inv,← Matrix.mul_assoc N.inv,N.inv_val,Matrix.one_mul]
    simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Fintype.sum_prod_type,P,Matrix.of_apply,slice,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  intro y
  obtain ⟨x,hx⟩ := hf (N.val *ᵥ y)
  exact ⟨P *ᵥ x,by
    rw [mulVec_mulVec,← hh,← mulVec_mulVec,hx,mulVec_mulVec,N.inv_val,one_mulVec]⟩

end Flat
end
end Holant.Residual.Detector

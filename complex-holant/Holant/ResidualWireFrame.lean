import Holant.ResidualWireRefinement

/-!
# The common tensor frame at a matched wire

The intersection factors are indexed by pairs of frontier sites.
Their tensor frame is unitary in the original wire metric. Both
one-sided decompositions have the expected products of dimensions.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {E D I J : Type} [Fintype D] [DecidableEq D]

def dualEmbedding [Fintype E] (T : TraceEmbedding E D) : TraceEmbedding E D where
  repr :=
    { toFun := fun X => (T.repr Xᵀ)ᵀ
      map_add' X Y := by rw [transpose_add, map_add, transpose_add]
      map_smul' c X := by rw [transpose_smul, map_smul, transpose_smul]; rfl }
  mul X Y := by
    change (T.repr (X * Y)ᵀ)ᵀ = (T.repr Xᵀ)ᵀ * (T.repr Yᵀ)ᵀ
    rw [transpose_mul, T.mul, transpose_mul]
  copies := T.copies
  positive := T.positive
  trace X := by
    change (T.repr Xᵀ)ᵀ.trace = _
    rw [trace_transpose, T.trace, trace_transpose]

theorem Realizes.dual [Fintype E] [DecidableEq E] {T : TraceEmbedding E D}
    {p : Sq D → Prop} (ht : Realizes T p) :
    Realizes (dualEmbedding T) (fun K => p Kᵀ) where
  unital := by
    change (T.repr (1 : Sq E)ᵀ)ᵀ = 1
    rw [transpose_one, ht.unital, transpose_one]
  adjoint X := by
    change (T.repr Xᵀ)ᵀᴴ = (T.repr Xᴴᵀ)ᵀ
    exact congrArg Matrix.transpose (ht.adjoint Xᵀ)
  image K := by
    rw [ht.image]
    constructor
    · rintro ⟨X, he⟩
      refine ⟨Xᵀ, ?_⟩
      change (T.repr Xᵀᵀ)ᵀ = K
      rw [transpose_transpose, he, transpose_transpose]
    · rintro ⟨X, rfl⟩
      exact ⟨Xᵀ, (transpose_transpose _).symm⟩

variable {V : I → Type} {W : J → Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]
  [∀ i, DecidableEq (V i)] [∀ j, DecidableEq (W j)]

def Crosses (L : Matrix (∀ i, V i) D ℂ) (R : Matrix (∀ j, W j) D ℂ)
    (u : I × J) (K : Sq D) := ToSlot Lᵀ u.1 Kᵀ ∧ ToSlot Rᵀ u.2 K

def siteDim (L : Matrix (∀ i, V i) D ℂ) (i : I) :=
  Module.finrank ℂ (Submodule.span ℂ {K | ToSlot Lᵀ i K})

/-- The input tests are the old root tests, full site rank on the
left and the joined slot tests at every site on that side. -/
structure JoinTests (L : Matrix (∀ i, V i) D ℂ) (R : Matrix (∀ j, W j) D ℂ) : Prop where
  full : ColumnFull L
  root : SlotTests Lᵀ
  support : ∀ i, IsUnit (Join.flatten (sliceSite L i) * (Join.flatten (sliceSite L i))ᴴ)
  joined : ∀ i, SlotTests (Join.row (sliceSite L i * Rᵀ))

variable {L : Matrix (∀ i, V i) D ℂ} {R : Matrix (∀ j, W j) D ℂ}
  [Nonempty D] [∀ i, Nonempty (V i)] [∀ j, Nonempty (W j)]

namespace JoinTests
variable (hl : JoinTests L R)
include hl

omit [∀ i, Nonempty (V i)] [∀ j, Nonempty (W j)] [∀ j, DecidableEq (W j)] in
theorem dim_shared (i : I) :
    Module.finrank ℂ (Submodule.span ℂ {K | Join.Shared (sliceSite L i) K}) = siteDim L i := by
  obtain ⟨B, b, d, n, T, ht⟩ := hl.root.one hl.full.marginal i
  have he (K : Sq D) : Join.Shared (sliceSite L i) K ↔ K ∈ LinearMap.range (dualEmbedding T).repr :=
    (sliceSite_shared _ _).trans (ht.dual.image K)
  rw [siteDim, Builds.span_image _ he, Builds.span_image _ ht.image]

omit [∀ j, Nonempty (W j)] in
theorem at_site (hr : ColumnFull R) (ht : SlotTests Rᵀ) (i : I) :
    ∃ (B : J → Type) (_ : ∀ j, Fintype (B j)) (_ : ∀ j, DecidableEq (B j))
      (_ : ∀ j, Nonempty (B j)) (G : ∀ j, TraceEmbedding (B j) D),
      (∀ j, Realizes (G j) (Crosses L R (i, j))) ∧
        siteDim L i = (∏ j, Fintype.card (B j)) ^ 2 := by
  obtain ⟨B, b, d, n, G, hg, hs⟩ :=
    Join.refine (hl.full.atSite i) hr (hl.support i) (sliceSite_star hl.full hl.root i)
      ht (hl.joined i)
  rw [hl.dim_shared] at hs
  refine ⟨B, b, d, n, G, ?_, hs⟩
  intro j
  have he : Join.Intersection (sliceSite L i) R j = Crosses L R (i, j) := by
    funext K
    exact propext (and_congr (sliceSite_shared i K) Iff.rfl)
  rw [← he]
  exact hg j

variable {B : I × J → Type} [∀ u, Fintype (B u)] [∀ u, DecidableEq (B u)]
  [∀ u, Nonempty (B u)] {G : ∀ u, TraceEmbedding (B u) D}

omit [∀ j, Nonempty (W j)] [∀ i, Nonempty (V i)] [∀ u, Nonempty (B u)] in
theorem commuting (hr : ColumnFull R) (ht : SlotTests Rᵀ)
    (hg : ∀ u, Realizes (G u) (Crosses L R u)) : CommutingFactors G where
  unital u := (hg u).unital
  adjoint u := (hg u).adjoint
  commute u v hne X Y := by
    obtain ⟨hu, hu'⟩ := ((hg u).image _).mpr ⟨X, rfl⟩
    obtain ⟨hv, hv'⟩ := ((hg v).image _).mpr ⟨Y, rfl⟩
    by_cases h : u.1 = v.1
    · exact ht.commute hr (fun e => hne (Prod.ext h e)) hu' hv'
    apply transpose_injective
    rw [transpose_mul, transpose_mul]
    exact hl.root.commute hl.full (Ne.symm h) hv hu

omit [∀ j, Nonempty (W j)] [∀ i, Nonempty (V i)] [∀ u, Nonempty (B u)]
    [∀ u, DecidableEq (B u)] [∀ j, DecidableEq (W j)] in
theorem size (hs : ∀ i, siteDim L i = (∏ j, Fintype.card (B (i, j))) ^ 2) :
    Fintype.card D = ∏ u, Fintype.card (B u) := by
  obtain ⟨A, a, d, n, T, ht, _⟩ := hl.root.decomposition hl.full.marginal
  have he := (hl.root.build hl.full.marginal ht Finset.univ).size
  have he' : {X | Through Lᵀ Finset.univ X} = Set.univ :=
    Set.eq_univ_of_forall (Through.all hl.full.marginal)
  rw [he', Submodule.span_univ, finrank_top, Module.finrank_matrix, Module.finrank_self,
    mul_one, ← pow_two] at he
  rw [Fintype.prod_prod_type, Nat.pow_left_injective (by decide : 2 ≠ 0) he]
  exact Finset.prod_congr rfl fun i _ => Nat.pow_left_injective (by decide : 2 ≠ 0)
    ((Builds.span_image _ (ht i).image).symm.trans (hs i))

omit [∀ j, Nonempty (W j)] in
theorem frame (hr : ColumnFull R) (ht : SlotTests Rᵀ) :
    ∃ (B : I × J → Type) (_ : ∀ u, Fintype (B u)) (_ : ∀ u, DecidableEq (B u))
      (_ : ∀ u, Nonempty (B u)) (G : ∀ u, TraceEmbedding (B u) D),
      (∀ u, Realizes (G u) (Crosses L R u)) ∧
      (∀ i, siteDim L i = (∏ j, Fintype.card (B (i, j))) ^ 2) ∧ Nonempty (TensorFrame G) := by
  choose B b d n G hg hs using hl.at_site hr ht
  let C (u : I × J) := B u.1 u.2
  let f (u : I × J) : Fintype (C u) := b _ _
  let g (u : I × J) : DecidableEq (C u) := d _ _
  let k (u : I × J) : Nonempty (C u) := n _ _
  let T (u : I × J) : TraceEmbedding (C u) D := G _ _
  have he (u) : Realizes (T u) (Crosses L R u) := hg _ _
  exact ⟨C, f, g, k, T, he, hs, (hl.commuting hr ht he).tensor_frame (hl.size hs)⟩

/-- Both sides have their old shared algebra dimensions in a single
common unitary tensor frame. -/
theorem common_frame (hr : JoinTests R L) :
    ∃ (B : I × J → Type) (_ : ∀ u, Fintype (B u)) (_ : ∀ u, DecidableEq (B u))
      (_ : ∀ u, Nonempty (B u)) (G : ∀ u, TraceEmbedding (B u) D),
      (∀ u, Realizes (G u) (Crosses L R u)) ∧
      (∀ i, siteDim L i = (∏ j, Fintype.card (B (i, j))) ^ 2) ∧
      (∀ j, siteDim R j = (∏ i, Fintype.card (B (i, j))) ^ 2) ∧ Nonempty (TensorFrame G) := by
  obtain ⟨B, b, d, n, G, hg, hs, hf⟩ := hl.frame hr.full hr.root
  refine ⟨B, b, d, n, G, hg, hs, ?_, hf⟩
  intro j
  obtain ⟨A, a, r, m, T, ht, he⟩ := hr.at_site hl.full hl.root j
  rw [he]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hv : Realizes (dualEmbedding (G (i, j))) (Crosses R L (j, i)) := by
    have hu := (hg (i, j)).dual
    have hw : (fun K => Crosses L R (i, j) Kᵀ) = Crosses R L (j, i) := by
      funext K
      simp only [Crosses, transpose_transpose, and_comm]
    rw [hw] at hu
    exact hu
  exact Nat.pow_left_injective (by decide : 2 ≠ 0)
    ((Builds.span_image _ (ht i).image).symm.trans (Builds.span_image _ hv.image))

end JoinTests
end
end Holant.Residual

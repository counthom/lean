import Holant.ResidualWireFrame

/-!
# Products of the common factors recover each old factor

A matrix-unit product from each row or column of the wire refinement is a
matrix unit for the corresponding old factor. Their span gives equality
of algebras. The joined tests on just one side suffice.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {D I J A : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
  {E : J → Type} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
  {T : ∀ j, TraceEmbedding (E j) D}

def Products (T : ∀ j, TraceEmbedding (E j) D) :=
  Submodule.span ℂ (Set.range fun z : (∀ j, E j) × (∀ j, E j) =>
    ordered T Finset.univ.toList z.1 z.2)

namespace CommutingFactors
variable [Nonempty D] [∀ j, Nonempty (E j)] (h : CommutingFactors T)
include h

theorem products_size : Module.finrank ℂ (Products T) = (∏ j, Fintype.card (E j)) ^ 2 := by
  let s := (Finset.univ : Finset J).toList
  have hs : s.Nodup := Finset.nodup_toList _
  let M := ordered T s
  have hm (x y z) : M x y * M y z = M x z := h.word_mul hs x y z
  have hf (x y u v) (hne : y ≠ u) : M x y * M u v = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact h.word_off hs _ _ _ _ ⟨i, by simp [s], hi⟩
  have hn (x y) : M x y ≠ 0 := by
    intro he
    obtain ⟨z, hz⟩ := h.word_seed hs
    apply hz
    change M z z = 0
    rw [← hm z y z, ← hm z x y, he, Matrix.mul_zero, Matrix.zero_mul]
  have hi : LinearIndependent ℂ (fun z : (∀ j, E j) × (∀ j, E j) => M z.1 z.2) := by
    apply Fintype.linearIndependent_iff.mpr
    rintro c hc ⟨x, y⟩
    have he := congrArg (fun N => M x x * N * M y y) hc
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_zero, Matrix.zero_mul] at he
    rw [Fintype.sum_eq_single (x, y)] at he
    · rw [hm, hm] at he
      exact (smul_eq_zero.mp he).resolve_right (hn x y)
    · rintro ⟨u, v⟩ hne
      by_cases hx : x = u
      · have hy : v ≠ y := fun he => hne (Prod.ext hx.symm he)
        rw [Matrix.mul_assoc, hf _ _ _ _ hy, Matrix.mul_zero, smul_zero]
      · rw [hf _ _ _ _ hx, Matrix.zero_mul, smul_zero]
  exact (finrank_span_eq_card hi).trans (by rw [Fintype.card_prod, Fintype.card_pi, pow_two])

end CommutingFactors

variable [Fintype A] [DecidableEq A] {R : TraceEmbedding A D} {p : Sq D → Prop}

omit [DecidableEq J] in
theorem Realizes.contains (hr : Realizes R p)
    (h : ∀ j X, p ((T j).repr X)) : Products T ≤ LinearMap.range R.repr := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x, y⟩, rfl⟩
  suffices hh : ∀ s, ordered T s x y ∈ LinearMap.range R.repr from hh _
  intro s
  induction s with
  | nil => exact ⟨1, hr.unital⟩
  | cons i s ih =>
    obtain ⟨X, hx⟩ := (hr.image _).mp (h i (single (x i) (y i) 1))
    obtain ⟨Y, hy⟩ := ih
    exact ⟨X * Y, by rw [R.mul, hx, hy, ordered_cons]; rfl⟩

theorem Realizes.generated [Nonempty D] [∀ j, Nonempty (E j)] (hr : Realizes R p)
    (ht : CommutingFactors T) (h : ∀ j X, p ((T j).repr X))
    (hs : Module.finrank ℂ (Submodule.span ℂ {X | p X}) = (∏ j, Fintype.card (E j)) ^ 2) :
    ∀ K, p K ↔ K ∈ Products T := by
  have he : Products T = LinearMap.range R.repr := by
    apply Submodule.eq_of_le_of_finrank_eq (hr.contains h)
    rw [ht.products_size, ← hs]
    have hh : {X | p X} = (LinearMap.range R.repr : Set (Sq D)) := Set.ext hr.image
    rw [hh, Submodule.span_eq]
  intro K
  rw [hr.image, he]

omit [DecidableEq J] in
theorem eq_of_equal_products {f g : J → ℕ} (h : ∀ j, f j ≤ g j)
    (hf : ∀ j, 0 < f j) (he : ∏ j, f j = ∏ j, g j) (j : J) : f j = g j := by
  apply (h j).eq_or_lt.resolve_right
  intro hn
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ g (Finset.mem_univ j)] at he
  have hh := Nat.mul_lt_mul_of_pos_right hn
    (Finset.prod_pos (s := Finset.univ.erase j) fun k _ => hf k)
  exact (not_lt_of_ge he.ge) (hh.trans_le (Nat.mul_le_mul_left _
    (Finset.prod_le_prod (fun k _ => h k))))

variable {V : I → Type} {W : J → Type} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]
  [∀ i, DecidableEq (V i)] [∀ j, DecidableEq (W j)]
  {L : Matrix (∀ i, V i) D ℂ} {M : Matrix (∀ j, W j) D ℂ}
  [Nonempty D] [∀ i, Nonempty (V i)]

/-- Every old factor is precisely the span of matrix-unit products
on its designated sites in the new tensor frame. -/
theorem JoinTests.refinement (hl : JoinTests L M) (hm : ColumnFull M) (ht : SlotTests Mᵀ) :
    ∃ (B : I × J → Type) (_ : ∀ u, Fintype (B u)) (_ : ∀ u, DecidableEq (B u))
      (_ : ∀ u, Nonempty (B u)) (G : ∀ u, TraceEmbedding (B u) D),
      (∀ u, Realizes (G u) (Crosses L M u)) ∧ Nonempty (TensorFrame G) ∧
      (∀ i K, ToSlot Lᵀ i Kᵀ ↔ K ∈ Products (fun j => G (i, j))) ∧
      (∀ j K, ToSlot Mᵀ j K ↔ K ∈ Products (fun i => G (i, j))) := by
  obtain ⟨B, b, d, n, G, hg, hs, hf⟩ := hl.frame hm ht
  have hc := hl.commuting hm ht hg
  have hr (i : I) : CommutingFactors (fun j => G (i, j)) :=
    ⟨fun _ => hc.unital _, fun _ => hc.adjoint _, fun _ _ he =>
      hc.commute _ _ (fun h => he (congrArg Prod.snd h))⟩
  have hk (j : J) : CommutingFactors (fun i => G (i, j)) :=
    ⟨fun _ => hc.unital _, fun _ => hc.adjoint _, fun _ _ he =>
      hc.commute _ _ (fun h => he (congrArg Prod.fst h))⟩
  refine ⟨B, b, d, n, G, hg, hf, ?_, ?_⟩
  · intro i
    obtain ⟨C, c, r, m, U, hu⟩ := hl.root.one hl.full.marginal i
    apply hu.dual.generated (hr i)
    · exact fun j X => (((hg (i,j)).image _).mpr ⟨X, rfl⟩).1
    rw [← hs i, siteDim, Builds.span_image _ hu.image, Builds.span_image _ hu.dual.image]
  · obtain ⟨C, c, r, m, U, hu, _⟩ := ht.decomposition hm.marginal
    have hy (j : J) (i : I) (X : Sq (B (i,j))) : ToSlot Mᵀ j ((G (i,j)).repr X) :=
      (((hg (i,j)).image _).mpr ⟨X, rfl⟩).2
    have hle (j : J) : (∏ i, Fintype.card (B (i,j))) ≤ Fintype.card (C j) := by
      have hh := Submodule.finrank_mono ((hu j).contains (hy j))
      rw [(hk j).products_size, LinearMap.finrank_range_of_inj (U j).injective,
        Module.finrank_matrix, Module.finrank_self, mul_one, ← pow_two] at hh
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hh
    have he : (∏ j, ∏ i, Fintype.card (B (i,j))) = ∏ j, Fintype.card (C j) := by
      have hh := (ht.build hm.marginal hu Finset.univ).size
      have he' : {X | Through Mᵀ Finset.univ X} = Set.univ :=
        Set.eq_univ_of_forall (Through.all hm.marginal)
      rw [he', Submodule.span_univ, finrank_top, Module.finrank_matrix, Module.finrank_self,
        mul_one, ← pow_two] at hh
      have hz := hl.size (B := B) hs
      rw [Fintype.prod_prod_type] at hz
      rw [Finset.prod_comm, ← hz, Nat.pow_left_injective (by decide : 2 ≠ 0) hh]
    intro j
    apply (hu j).generated (hk j) (hy j)
    rw [Builds.span_image _ (hu j).image, eq_of_equal_products hle
      (fun _ => Finset.prod_pos fun _ _ => Fintype.card_pos) he j]

end
end Holant.Residual

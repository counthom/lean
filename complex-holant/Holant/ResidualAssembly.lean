import Holant.ResidualTensorFrame

/-!
# Assembling an arbitrary collection of disjoint factors

A split combines the two collections of local matrix algebras. The
dimension is multiplied, because the two bounds on the doubled rank
agree. This procedure can be iterated along any binary grouping.
-/

namespace Holant.Residual
open Matrix Measurement Classical
open scoped Kronecker
noncomputable section

variable {A B C I J W : Type} {D : J → Type} [Fintype A] [DecidableEq A]
  [Fintype B] [Fintype C] [Fintype W] [DecidableEq B] [DecidableEq C]

/-- A concrete full matrix factor representing the specified actions. -/
structure Realizes [Fintype I] (T : TraceEmbedding I A) [DecidableEq I] (p : Sq A → Prop) : Prop where
  unital : T.repr 1 = 1
  adjoint : ∀ X, (T.repr X)ᴴ = T.repr Xᴴ
  image : ∀ X, p X ↔ X ∈ LinearMap.range T.repr

namespace PairBlock
variable [Nonempty A] {H : Sq (A × B)} (d : PairBlock H)

omit [Nonempty A] [DecidableEq A] [DecidableEq B] in
theorem factor_adjoint (X : Sq d.D) : (d.factor.repr X)ᴴ = d.factor.repr Xᴴ := by
  rw [factor_apply, factor_apply, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem realizes (hu : IsUnit (partialLeft H)) : Realizes d.factor (Transfers H) where
  unital := d.factor_one hu
  adjoint := d.factor_adjoint
  image X := by
    rw [d.transfers_iff hu]
    exact exists_congr fun _ => eq_comm

end PairBlock

variable [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [DecidableEq J]

/-- The properties tracked when building the factors on a subset of slots. -/
structure Builds (T : ∀ j, TraceEmbedding (D j) A) (s : Finset J) (p : Sq A → Prop) : Prop where
  unital : ∀ j ∈ s, (T j).repr 1 = 1
  adjoint : ∀ j ∈ s, ∀ X, ((T j).repr X)ᴴ = (T j).repr Xᴴ
  commute : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ X Y,
    (T i).repr X * (T j).repr Y = (T j).repr Y * (T i).repr X
  inside : ∀ j ∈ s, ∀ X, p ((T j).repr X)
  size : Module.finrank ℂ (Submodule.span ℂ {X | p X}) = (∏ j ∈ s, Fintype.card (D j)) ^ 2

namespace Builds
variable {T : ∀ j, TraceEmbedding (D j) A} {s t : Finset J} {p : Sq A → Prop}

omit [DecidableEq A] [DecidableEq J] [∀ j, DecidableEq (D j)] in
theorem span_image {L : Type} [Fintype L] (E : TraceEmbedding L A)
    (he : ∀ X, p X ↔ X ∈ LinearMap.range E.repr) :
    Module.finrank ℂ (Submodule.span ℂ {X | p X}) = Fintype.card L ^ 2 := by
  have hh : {X | p X} = (LinearMap.range E.repr : Set (Sq A)) := Set.ext he
  rw [hh, Submodule.span_eq, LinearMap.finrank_range_of_inj E.injective, Module.finrank_matrix,
    Module.finrank_self, mul_one, pow_two]

omit [DecidableEq J] in
theorem leaf {j : J} (h : Realizes (T j) p) : Builds T {j} p where
  unital i hi := by obtain rfl := Finset.mem_singleton.mp hi; exact h.unital
  adjoint i hi := by obtain rfl := Finset.mem_singleton.mp hi; exact h.adjoint
  commute i hi k hk hne := (hne ((Finset.mem_singleton.mp hi).trans
    (Finset.mem_singleton.mp hk).symm)).elim
  inside i hi X := by
    obtain rfl := Finset.mem_singleton.mp hi
    exact (h.image _).mpr ⟨X, rfl⟩
  size := by rw [Finset.prod_singleton]; exact span_image (T j) h.image

variable [Nonempty A] {Z : Matrix (A × B × C) W ℂ}

theorem merge [Fintype I] {G : I → Sq (A × A)}
    (l : Builds T s (Transfers (dropRight (Z * Zᴴ))))
    (r : Builds T t (Transfers (dropMiddle (Z * Zᴴ)))) (hst : Disjoint s t)
    (d : PairBlock (Z * Zᴴ)) (b : PairBlock (dropRight (Z * Zᴴ)))
    (c : PairBlock (dropMiddle (Z * Zᴴ))) (hu : IsUnit (partialLeft (Z * Zᴴ)))
    (h : TestedDoubled G (Z * Zᴴ)) (hf : ReversedTrace G) :
    Builds T (s ∪ t) (Transfers (Z * Zᴴ)) where
  unital i hi := (Finset.mem_union.mp hi).elim (l.unital i) (r.unital i)
  adjoint i hi := (Finset.mem_union.mp hi).elim (l.adjoint i) (r.adjoint i)
  commute := by
    intro i hi j hj hne X Y
    rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
    · exact l.commute i hi j hj hne X Y
    · exact (transfer_disjoint hu (l.inside i hi X) (r.inside j hj Y)).1
    · exact (transfer_disjoint hu (l.inside j hj Y) (r.inside i hi X)).1.symm
    · exact r.commute i hi j hj hne X Y
  inside := by
    intro i hi X
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨Y, he⟩ := transfer_right (l.inside i hi X)
      exact ⟨Y ⊗ₖ 1, he⟩
    · obtain ⟨Y, he⟩ := transfer_middle (r.inside i hi X)
      exact ⟨1 ⊗ₖ Y, he⟩
  size := by
    have hb : IsUnit (partialLeft (dropRight (Z * Zᴴ))) := by rw [partial_dropRight]; exact hu
    have hc : IsUnit (partialLeft (dropMiddle (Z * Zᴴ))) := by rw [partial_dropMiddle]; exact hu
    rw [Finset.prod_union hst, mul_pow, ← l.size, ← r.size,
      span_image d.factor (d.realizes hu).image, span_image b.factor (b.realizes hb).image,
      span_image c.factor (c.realizes hc).image]
    apply le_antisymm
    · rw [← d.doubled_rank hu, ← b.doubled_rank hb, ← c.doubled_rank hc]
      exact h.rank_bound hf d hu
    · have he := sharedProduct_size b c hu
      rwa [sharedProduct_eq d b c hu h hf, LinearMap.finrank_range_of_inj d.factor.injective,
        Module.finrank_matrix, Module.finrank_self, mul_one, ← pow_two] at he

theorem finish [Fintype J] [∀ j, Nonempty (D j)] (h : Builds T Finset.univ p)
    (hp : ∀ X, p X) : Nonempty (TensorFrame T) := by
  have hc : CommutingFactors T :=
    ⟨fun i => h.unital i (Finset.mem_univ _), fun i => h.adjoint i (Finset.mem_univ _),
      fun i j => h.commute i (Finset.mem_univ _) j (Finset.mem_univ _)⟩
  have hs : {X | p X} = Set.univ := Set.eq_univ_of_forall hp
  have he := h.size
  rw [hs, Submodule.span_univ, finrank_top, Module.finrank_matrix, Module.finrank_self,
    mul_one, ← pow_two] at he
  exact hc.tensor_frame (Nat.pow_left_injective (by decide : 2 ≠ 0) he)

end Builds
end
end Holant.Residual

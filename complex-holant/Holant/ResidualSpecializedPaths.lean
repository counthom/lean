import Holant.ResidualFlatOrbit

/-!
# Specialization of two-sided atoms and their transports

Different trees may have different exceptional parameters at which a
chosen chart fails. A finite chain of transfers has a joint chart. The
two sides of an atom are viewed in dual coordinates across the wire.
Their intersection has constant dimension once it is a copy of the
fixed matrix algebra at every parameter, including the limit.
-/

namespace Holant.Residual.Detector
open Matrix Module Classical
noncomputable section

variable {K I W U V D : Type} [Field K] {s : Set K} {z : K}
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]

/-- A regular chart off a finite exceptional set. The regularity
condition always includes the distinguished point z. -/
def Varies (s : Set K) (z : K) (P : K → Submodule K (W → K)) : Prop :=
  ∃ E : Set K, E.Finite ∧ RegularSpace (s \ E) z P

theorem RegularSpace.rank {P : K → Submodule K (W → K)} (h : RegularSpace s z P)
    (t : K) (ht : t ∈ s) : finrank K (P t) = finrank K (P z) := by
  obtain ⟨S,_,_,he⟩ := h
  obtain ⟨hu,hh⟩ := he t (Set.mem_insert_of_mem _ ht)
  rw [← hh]
  exact (Submodule.equivMapOfInjective _ (mulVec_injective_of_isUnit hu) (P z)).finrank_eq.symm

namespace Varies
variable {P Q : K → Submodule K (W → K)}

theorem congr (h : Varies s z P) (he : ∀ t ∈ insert z s, P t = Q t) : Varies s z Q := by
  obtain ⟨E,hE,S,hs,hz,hS⟩ := h
  refine ⟨E,hE,S,hs,hz,fun t ht => ?_⟩
  rw [← he z (Set.mem_insert _ _), ← he t (Set.insert_subset_insert Set.sdiff_subset ht)]
  exact hS t ht

theorem joint (h : Varies s z P) {Y : K → Submodule K (U → K)} (g : Varies s z Y) :
    ∃ E : Set K, E.Finite ∧ RegularSpace (s \ E) z P ∧ RegularSpace (s \ E) z Y := by
  obtain ⟨E,hE,hp⟩ := h
  obtain ⟨F,hF,hq⟩ := g
  exact ⟨E ∪ F,hE.union hF,hp.shrink (Set.sdiff_subset_sdiff_right Set.subset_union_left),
    hq.shrink (Set.sdiff_subset_sdiff_right Set.subset_union_right)⟩

theorem same (h : Varies s z P) (g : Varies s z Q) (hs : s.Infinite)
    (he : ∀ t ∈ s, P t = Q t) : P z = Q z := by
  obtain ⟨E,hE,hp,hq⟩ := h.joint g
  exact hp.same hq (hs.sdiff hE) (fun t ht => he t ht.1)

theorem meet (h : Varies s z P) (g : Varies s z Q)
    (hr : ∀ t ∈ s, finrank K ↥(P t ⊓ Q t) = finrank K ↥(P z ⊓ Q z)) :
    Varies s z (fun t => P t ⊓ Q t) := by
  obtain ⟨E,hE,hp,hq⟩ := h.joint g
  obtain ⟨F,hF,hh⟩ := hp.intersection hq (fun t ht => hr t ht.1)
  exact ⟨E ∪ F,hE.union hF,by rw [← Set.sdiff_sdiff]; exact hh⟩

theorem map (h : Varies s z P) (T : (W → K) →ₗ[K] (U → K)) (hi : Function.Injective T) :
    Varies s z (fun t => Submodule.map T (P t)) := by
  obtain ⟨E,hE,hp⟩ := h
  have he : (LinearMap.toMatrix' T).mulVecLin = T := Matrix.toLin'_toMatrix' T
  have hr (t) (ht : t ∈ s \ E) :
      finrank K (Submodule.map (LinearMap.toMatrix' T).mulVecLin (P t)) =
      finrank K (Submodule.map (LinearMap.toMatrix' T).mulVecLin (P z)) := by
    rw [he, ← (Submodule.equivMapOfInjective T hi (P t)).finrank_eq,
      ← (Submodule.equivMapOfInjective T hi (P z)).finrank_eq, hp.rank _ ht]
  obtain ⟨F,hF,hh⟩ := hp.image (Regular.constant _ _ _) hr
  rw [he,Set.sdiff_sdiff] at hh
  exact ⟨E ∪ F,hE.union hF,hh⟩

end Varies

/-- Dual-coordinate identification for the two ends of a wire. -/
def flip : (W × W → K) →ₗ[K] (W × W → K) := LinearMap.funLeft K K Prod.swap

omit [Fintype W] [DecidableEq W] in
theorem flip_apply (X : Matrix W W K) : flip (Flat.entries X) = Flat.entries Xᵀ := rfl

omit [Fintype W] [DecidableEq W] in
theorem flip_injective : Function.Injective (flip (K := K) (W := W)) :=
  Function.LeftInverse.injective (g := flip) (fun _ => rfl)

variable [Fintype D] [DecidableEq D]
  {A : K → Realization D W K} {B : K → Realization D U K}

omit [DecidableEq W] [DecidableEq D] in
theorem Realization.dimension (A : Realization D W K) :
    finrank K A.space = finrank K (Matrix D D K) :=
  LinearMap.finrank_range_of_inj A.faithful

omit [DecidableEq D] in
theorem Realization.two_sided {P Q : K → Submodule K (W × W → K)}
    (h : Varies s z P) (g : Varies s z Q)
    (he : ∀ t ∈ insert z s, (A t).space = P t ⊓ Submodule.map flip (Q t)) :
    Varies s z (fun t => (A t).space) := by
  have hh := g.map flip flip_injective
  have hr (t) (ht : t ∈ s) : finrank K ↥(P t ⊓ Submodule.map flip (Q t)) =
      finrank K ↥(P z ⊓ Submodule.map flip (Q z)) := by
    rw [← he _ (Set.mem_insert_of_mem _ ht), ← he _ (Set.mem_insert _ _),
      Realization.dimension, Realization.dimension]
  exact (h.meet hh hr).congr (fun t ht => (he t ht).symm)

section Slices
variable [Fintype I] [DecidableEq I]
  {F : K → Matrix U (W × I) K}

omit [DecidableEq D] in
theorem Flat.varies (h : Regular s z F) (ho : ∀ t ∈ s, Flat.Orbit (F t) (F z)) :
    Varies s z (fun t => Flat.space (F t)) := Flat.regular_space h ho

omit [DecidableEq D] in
omit [DecidableEq W] [DecidableEq I] in
theorem Flat.unique {G : Matrix U (W × I) K} (hr : Function.Surjective G.mulVec)
    {Y Z : Matrix U U K} (he : ∀ i, Y * Flat.slice G i = Z * Flat.slice G i) : Y = Z := by
  have hh : Y * G = Z * G := by
    ext u x
    exact congrArg (fun M => M u x.1) (he x.2)
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨v,hv⟩ := hr (Pi.single i 1)
  rw [← hv, mulVec_mulVec, hh, mulVec_mulVec]
end Slices

/-- A passage with an individual finite exceptional set. -/
def Route (s : Set K) (z : K) (A : K → Realization D W K)
    (B : K → Realization D U K) (M : K → (Matrix D D K)ˣ) : Prop :=
  ∃ E : Set K, E.Finite ∧ Passage (s \ E) z A B M

namespace Route

variable [Fintype V] [DecidableEq V] {C : K → Realization D V K}
  {M N : K → (Matrix D D K)ˣ}

/-- At a full-rank output slot there is no need to assume uniqueness
of the transfer. The motion identity gives a regular algebra map. -/
theorem of_tensor [Fintype I] {F : K → Matrix U (W × I) K} (h : Regular s z F)
    (ha : Varies s z (fun t => (A t).space)) (hb : Varies s z (fun t => (B t).space))
    (hr : ∀ t ∈ insert z s, Function.Surjective (F t).mulVec)
    (he : ∀ t ∈ insert z s, ∀ X i, (B t).repr ((M t).val * X * (M t).inv) * Flat.slice (F t) i =
      Flat.slice (F t) i * (A t).repr X) : Route s z A B M := by
  obtain ⟨E,hE,hp,hq⟩ := ha.joint hb
  refine ⟨E,hE,Flat.passage (h.shrink Set.sdiff_subset) hp hq ?_⟩
  intro t ht X Y
  have ht' : t ∈ insert z s := Set.insert_subset_insert Set.sdiff_subset ht
  exact ⟨fun hxy => (B t).injective (Flat.unique (hr t ht')
    (fun i => (hxy i).trans (he t ht' X i).symm)),fun h => by rw [h]; exact he _ ht' X⟩

theorem compose (h : Route s z A B M) (g : Route s z B C N) :
    Route s z A C (fun t => N t * M t) := by
  obtain ⟨E,hE,hp⟩ := h
  obtain ⟨F,hF,hq⟩ := g
  exact ⟨E ∪ F,hE.union hF,(hp.shrink (Set.sdiff_subset_sdiff_right Set.subset_union_left)).compose
    (hq.shrink (Set.sdiff_subset_sdiff_right Set.subset_union_right))⟩

theorem projective [Nonempty D] (h : Route s z A B M) (g : Route s z A B N)
    (hs : s.Infinite) (he : ∀ t ∈ s, ∃ a : K, a ≠ 0 ∧ (M t).val = a • (N t).val) :
    ∃ a : K, a ≠ 0 ∧ (M z).val = a • (N z).val := by
  obtain ⟨E,hE,hp⟩ := h
  obtain ⟨F,hF,hq⟩ := g
  exact (hp.shrink (Set.sdiff_subset_sdiff_right Set.subset_union_left)).projective
    (hq.shrink (Set.sdiff_subset_sdiff_right Set.subset_union_right)) (hs.sdiff (hE.union hF))
    (fun t ht => he t ht.1)

theorem trace [Nonempty D] (h : Route s z A A M) (hs : s.Infinite)
    {P : (Matrix D D K)ˣ} (he : ∀ t ∈ s, ∃ a : K, a ≠ 0 ∧ (M t).val = a • P.val)
    (hr : (Fintype.card D : K) ≠ 0) : P.val.trace = 0 ↔ (M z).val.trace = 0 := by
  obtain ⟨E,hE,hp⟩ := h
  exact hp.trace (hs.sdiff hE) (fun t ht => he t ht.1) hr

end Route
end
end Holant.Residual.Detector

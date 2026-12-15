import Holant.ResidualWireIntersections

/-!
# Decomposing a wire factor after a join

At a fixed site on the left the new factors are the intersections with
the old right factors. Their squared dimensions multiply to the dimension
of the old algebra. This works even if the right frontier is empty.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {I J A P D : Type} {V : J → Type} [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J] [∀ j, Fintype (V j)] [Nonempty D]
  {R : Matrix (∀ j, V j) D ℂ}

theorem SlotTests.star [∀ j, DecidableEq (V j)] (ht : SlotTests Rᵀ)
    (hr : ColumnFull R) (j : J) (K : Sq D) (h : ToSlot Rᵀ j K) : ToSlot Rᵀ j Kᴴ := by
  obtain ⟨E, e, r, n, T, he⟩ := ht.one hr.marginal j
  exact he.star h

theorem SlotTests.commute [∀ j, DecidableEq (V j)] (ht : SlotTests Rᵀ)
    (hr : ColumnFull R) {j k : J} (hne : j ≠ k) {X Y : Sq D}
    (hx : ToSlot Rᵀ j X) (hy : ToSlot Rᵀ k Y) : X * Y = Y * X := by
  obtain ⟨E, e, r, n, T, he, _⟩ := ht.decomposition hr.marginal
  obtain ⟨U, rfl⟩ := ((he _).image _).mp hx
  obtain ⟨W, rfl⟩ := ((he _).image _).mp hy
  exact (ht.build hr.marginal he Finset.univ).commute j (Finset.mem_univ _)
    k (Finset.mem_univ _) hne U W

namespace Join

theorem prod_far (g : Option J → ℕ) :
    (∏ j ∈ far J, g j) = ∏ j : J, g (some j) := by
  symm
  apply Finset.prod_bij (fun j _ => some j)
  · intro j _; simp [far]
  · intro i _ j _ he; exact Option.some.inj he
  · rintro (_ | j) hj
    · simp [far] at hj
    · exact ⟨j, Finset.mem_univ _, rfl⟩
  · exact fun _ _ => rfl

variable [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]
  [Nonempty P] [∀ j, DecidableEq (V j)] {L : Matrix (P × A) D ℂ}

theorem refine (hl : ColumnFull L) (hr : ColumnFull R)
    (hu : IsUnit (flatten L * (flatten L)ᴴ))
    (ha : ∀ K, Shared L K → Shared L Kᴴ)
    (hb : SlotTests Rᵀ) (h : SlotTests (row (L * Rᵀ))) :
    ∃ (E : J → Type) (_ : ∀ j, Fintype (E j)) (_ : ∀ j, DecidableEq (E j))
      (_ : ∀ j, Nonempty (E j)) (G : ∀ j, TraceEmbedding (E j) D),
      (∀ j, Realizes (G j) (Intersection L R j)) ∧
        Module.finrank ℂ (Submodule.span ℂ {K | Shared L K}) =
          (∏ j, Fintype.card (E j)) ^ 2 := by
  have hh := (row_full hr).mpr hu
  obtain ⟨B, b, d, n, T, ht, _⟩ := h.decomposition hh
  choose G hg using fun j => factor hl hr ha (hb.star hr j) (ht (some j))
  refine ⟨fun j => B (some j), fun j => b _, fun j => d _, fun j => n _, G, hg, ?_⟩
  rw [shared_size hl hr hu, (h.build hh ht (far J)).size, prod_far]

end Join

variable {W : I → Type} [Fintype I] [DecidableEq I] [∀ i, Fintype (W i)]

def sliceSite (L : Matrix (∀ i, W i) D ℂ) (i : I) :
    Matrix (W i × (∀ j, Others W i j)) D ℂ :=
  of fun a d => L (putSite i a.1 a.2) d

variable {L : Matrix (∀ i, W i) D ℂ}

omit [Fintype I] [∀ i, Fintype (W i)] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem sliceSite_left (i : I) (x : ∀ i, W i) (d : D) :
    sliceSite L i (x i, fun j => x j.val) d = L x d := by
  simp [sliceSite, putSite_all]

omit [Nonempty D] in
theorem ColumnFull.atSite (hl : ColumnFull L) (i : I) : ColumnFull (sliceSite L i) := by
  apply ColumnFull.of_marginal
  rw [row_full_iff]
  intro X Y h
  apply hl.cancel_transpose
  ext d x
  have hh := congrArg (fun M => M d (x i, fun j => x j.val)) h
  simpa only [mul_apply, transpose_apply, sliceSite_left] using hh

variable [∀ i, DecidableEq (W i)]

omit [DecidableEq D] [Nonempty D] in
theorem sliceSite_carries (i : I) (X : Sq (W i)) (K : Sq D) :
    Join.Carries (sliceSite L i) X K ↔ axis i X * L = L * K := by
  have he (a : W i) (z : ∀ j, Others W i j) (d : D) :
      (X * Join.flatten (sliceSite L i)) a (z, d) = (axis i X * L) (putSite i a z) d := by
    change _ = (axis i X *ᵥ (fun x => L x d)) (putSite i a z)
    rw [axis_action, mul_apply]
    have ha : putSite i a z i = a := by simp [putSite]
    simp only [ha, putSite_update, Join.flatten, sliceSite, of_apply]
  constructor
  · intro h
    ext x d
    rw [← putSite_all i x, ← he, Join.flatten_action, show _ = _ from h]
    rfl
  · intro h
    ext ⟨a, z⟩ d
    rw [← Join.flatten_action, he, h]
    rfl

omit [DecidableEq D] [Nonempty D] in
theorem sliceSite_shared (i : I) (K : Sq D) :
    Join.Shared (sliceSite L i) K ↔ ToSlot Lᵀ i Kᵀ := by
  rw [Join.toSlot_matrix, transpose_transpose]
  exact exists_congr fun X => sliceSite_carries i X K

theorem sliceSite_star (hl : ColumnFull L) (ha : SlotTests Lᵀ) (i : I) (K : Sq D)
    (hk : Join.Shared (sliceSite L i) K) : Join.Shared (sliceSite L i) Kᴴ := by
  rw [sliceSite_shared] at hk ⊢
  exact ha.star hl i _ hk

end
end Holant.Residual

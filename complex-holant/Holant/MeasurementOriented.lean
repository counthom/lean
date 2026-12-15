import Holant.MeasurementAxes

/-!
# Equally oriented measurements on an actual bundle

One copy of the exact paired alphabet suffices. Two independent tuples
of classical wires select the character and the word. Each row uses the
same tuple labels and the same two bundles of physical copies. Only the
word tuple is summed out.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {I J G D A B : Type} {k : Subfield ℂ} {Γ : Menu}
variable {t : Bundle I} {a : Bundle A} {b : Bundle D}

variable [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

theorem Exposed.ordered (F : J → I → Sq D) (hc : Copies k Γ t)
    (ht : Has k Γ b 1) (hf : ∀ j, Exposed k Γ t b (F j)) (l : List J) :
    Exposed k Γ t b (fun x => (l.map fun j => F j x).prod) := by
  induction l with
  | nil => exact .fixed hc ht
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf j).mul ih hc

variable [Fintype A] [DecidableEq A]

theorem ordered_weighted (l : List J) (e : A ≃ D) (c : J → ℂˣ) (M : J → Sq D) :
    (l.map fun j => (c j : ℂ) • (M j).submatrix e e).prod =
      ((l.map c).prod : ℂˣ).val • (l.map M).prod.submatrix e e := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, ih, Units.val_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, submatrix_mul_equiv]
    rw [mul_comm ((l.map c).prod : ℂˣ).val]

variable [Fintype G]

theorem Resolution.submatrix {F : G → Sq D} (h : Resolution F) (e : A ≃ D) :
    Resolution (fun g => (F g).submatrix e e) := by
  constructor
  · intro g
    change (F g).submatrix e e * (F g).submatrix e e = _
    rw [submatrix_mul_equiv, (h.idempotent g).eq]
  · intro x y hn
    rw [submatrix_mul_equiv, h.disjoint _ _ hn, submatrix_zero]
    rfl
  · rw [← submatrix_one_equiv e, ← h.complete]
    ext i j
    simp only [submatrix_apply, Matrix.sum_apply]
  · intro x
    rw [rank_submatrix, h.rank]

namespace RaySystem
variable [CommGroup G] [DecidableEq G] [Nonempty D] (P : RaySystem G D) {u : Bundle G}

theorem paired_identity (h : Exposed k Γ u (b ⊙ₕ b) (fun g => gateOf (P.U g)))
    (hc : Copies k Γ u) : Has k Γ b 1 := by
  have ht := h.pin hc 1
  rw [P.one, gateOf, inv_one, Units.val_one, one_kronecker_one] at ht
  exact identity_from_pair ht

variable [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
  {c : Bundle B} {e : A ≃ (J → D)} {f : B ≃ (J → G)}
  {v : J → J ⊕ J → ℤ} {q : ℕ}

theorem exposed_measurement (h : Exposed k Γ u (b ⊙ₕ b) (fun g => gateOf (P.U g)))
    (hc : Copies k Γ u) (hp : Sites b a e) (hl : Sites u c f) (hv : IntegerRows q v) :
    Exposed k Γ c (a ⊙ₕ a) (fun s => (P.measurement v (f s)).submatrix (doubles e) (doubles e)) := by
  have ht := P.paired_identity h hc
  have hc' := hl.repeated.copies hc
  let F (i : J) (z : B × B) : Sq (A × A) :=
    (P.omega (f z.1 i) (f z.2 i) : ℂ) • onDoubles e (v i) (P.U (f z.2 i))
  have hf (i : J) : Exposed k Γ (c ⊙ₕ c) (a ⊙ₕ a) (F i) := by
    have hu := (hp.balance h hc ht hv i).lift_right hc
    exact hl.extract hc i (hu.weight (hc.product hc) (P.bicharacter h))
  have hh := Exposed.ordered F (hc'.product hc') ((hp.repeated.pair hp.repeated).identity ht)
    hf Finset.univ.toList
  have hs := (hh.sum_labels hc').scale (k.inv_mem (natCast_mem k (Fintype.card (J → G))))
  apply Draw.without_change hs
  rintro ⟨s, x, y⟩
  simp only [F, onDoubles, ordered_weighted, Finset.prod_map_toList, measurement, action,
    Matrix.smul_apply, Matrix.sum_apply, submatrix_apply]
  exact congrArg (fun z : ℂ => (Fintype.card (J → G) : ℂ)⁻¹ • z) (f.sum_comp
    (fun z => ((∏ j, P.omega (f s j) (z j) : ℂˣ) : ℂ) • P.action v z (doubles e x) (doubles e y)))

/-- The label rule now names the distinct one-dimensional lines on the
physical copies. -/
theorem oriented_labels {N : ℕ}
    (h : Exposed k Γ u (b ⊙ₕ b) (fun g => gateOf (P.U g))) (hc : Copies k Γ u)
    (hp : Sites b a e) (hn : Fintype.card G ∣ N) (hv : IntegerRows (2 * N) v) :
    ∃ (Δ : Menu) (n : ℕ), Extends k Γ Δ ∧
      Labels k Δ n (a ⊙ₕ a) (fun s => (P.measurement v s).submatrix (doubles e) (doubles e)) := by
  classical
  obtain ⟨T, w, g, hg⟩ := Sites.exists_sites u J
  let : Finite T := w.finite
  let : Fintype T := Fintype.ofFinite T
  have hs := P.exposed_measurement h hc hp hg hv
  apply ((P.measurement_resolution hn hv).submatrix (doubles e)).labels hs
    (hg.repeated.copies hc)
  · exact fun i => Or.inr ⟨g i, rfl⟩
  · intro s
    obtain ⟨i, rfl⟩ := g.surjective s
    exact ⟨i, rfl⟩

end RaySystem
end
end Holant.Measurement

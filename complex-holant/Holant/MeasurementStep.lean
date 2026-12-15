import Holant.MeasurementControlled

/-!
# One simultaneous refinement round

Each dependent family keeps the label of the current block. The adjoints
needed here are only those of the original exposed letters and of the
already constructed projections. The sum over the independent old letter
is inverted on its support using a single power operation.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {I J D : Type} {k : Subfield ℂ} {Γ : Menu}
variable {a : Bundle I} {c : Bundle J} {b : Bundle D}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype D]
variable {P : I → Sq D} {M : J → Sq D}

def restricted (P : I → Sq D) (M : J → Sq D) (x : I × J) : Sq D :=
  restrictTo (P x.1) M x.2

namespace Exposed

theorem restrict_both (h : Exposed k Γ c b M)
    (ha : Exposed k Γ c b (fun j => (M j)ᴴ)) (hp : Exposed k Γ a b P)
    (hc : Copies k Γ c) (hd : Copies k Γ a) (ho : ∀ i, Projection (P i)) :
    Exposed k Γ (a ⊙ₕ c) b (restricted P M) ∧
      Exposed k Γ (a ⊙ₕ c) b (fun x => (restricted P M x)ᴴ) := by
  let R (x : I × J) := P x.1
  have hr : Exposed k Γ (a ⊙ₕ c) b R := hp.lift_left hc
  have ht := hd.product hc
  constructor
  · exact (hr.mul (h.lift_right hd) ht).mul hr ht
  · have he : (fun x => (restricted P M x)ᴴ) = restricted P (fun j => (M j)ᴴ) := by
      funext x
      simp only [restricted, restrictTo, conjTranspose_mul, (ho x.1).hermitian,
        Matrix.mul_assoc]
    rw [he]
    exact (hr.mul (ha.lift_right hd) ht).mul hr ht

theorem restrict_fixed {A : Sq D} (h : Exposed k Γ c b M)
    (ha : Exposed k Γ c b (fun j => (M j)ᴴ)) (hp : Has k Γ b A)
    (hc : Copies k Γ c) (ho : Projection A) :
    Exposed k Γ c b (restrictTo A M) ∧
      Exposed k Γ c b (fun j => (restrictTo A M j)ᴴ) := by
  have hr : Exposed k Γ c b (fun _ => A) := by
    apply Draw.without_change (.pair (hc.ones true) hp)
    intro z
    exact one_mul _
  constructor
  · exact (hr.mul h hc).mul hr hc
  · have he : (fun j => (restrictTo A M j)ᴴ) = restrictTo A (fun j => (M j)ᴴ) := by
      funext j
      simp only [restrictTo, conjTranspose_mul, ho.hermitian, Matrix.mul_assoc]
    rw [he]
    exact (hr.mul ha hc).mul hr hc

theorem normalize_trace (h : Exposed k Γ c b M) (hc : Copies k Γ c) :
    ∃ Δ, Extends k Γ Δ ∧ Exposed k Δ c b (fun j => normalize (M j)) := by
  have hs := (h.mul h hc).trace
  obtain ⟨Δ, e, hi⟩ := hc.reweight hs invMonoidWithZeroHom (fun _ hz => k.inv_mem hz)
  have he := ((h.keep e).weight (hc.keep e) hi).weight (hc.keep e)
    (Draw.mono e.keep h.trace)
  refine ⟨Δ, e, ?_⟩
  have hf : (fun j => normalize (M j)) =
      (fun j => (M j).trace • ((M j * M j).trace⁻¹ • M j)) := by
    funext j
    rw [normalize, div_eq_mul_inv, mul_smul]
  rw [hf]
  exact he

variable [DecidableEq D]

theorem identity_from_span (h : Exposed k Γ c b M)
    (ha : Exposed k Γ c b (fun j => (M j)ᴴ)) (hc : Copies k Γ c)
    (hs : Submodule.span ℂ (Set.range M) = ⊤) :
    ∃ Δ, Extends k Γ Δ ∧ Has k Δ b 1 := by
  let A := ∑ j, (M j)ᴴ * M j
  have ho : Corner 1 M := by
    refine ⟨⟨conjTranspose_one, Matrix.one_mul _⟩,
      fun i => Matrix.one_mul _, fun i => Matrix.mul_one _, fun X => ?_⟩
    rw [hs]
    exact Submodule.mem_top
  have hu : IsUnit A := by simpa [gramSum, A] using ho.gram_unit
  have hm : Has k Γ b A := (ha.mul h hc).sum hc
  have e := Extends.inv hc.over hm hu
  have hi : Has k (arrow b b A⁻¹ :: Γ) b A⁻¹ := .named List.mem_cons_self
  refine ⟨_, e, ?_⟩
  have ht := (hm.keep e).mul hi
  rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)] at ht
  exact ht

theorem next_round (h : Exposed k Γ c b M)
    (ha : Exposed k Γ c b (fun j => (M j)ᴴ)) (hp : Exposed k Γ a b P)
    (hc : Copies k Γ c) (hd : Copies k Γ a) (ho : ∀ i, Projection (P i))
    (hs : Submodule.span ℂ (Set.range M) = ⊤) :
    ∃ Δ, Extends k Γ Δ ∧
      Exposed k Δ (a ⊙ₕ c) b (fun x => nextBlock M (P x.1) x.2) := by
  let Q (x : I × J) := (restricted P M x)ᴴ * restricted P M x
  let H (i : I) := ∑ j, Q (i,j)
  have hcorner (i : I) := (ho i).corner hs
  obtain ⟨hm, hm'⟩ := h.restrict_both ha hp hc hd ho
  have hq : Exposed k Γ (a ⊙ₕ c) b Q := hm'.mul hm (hd.product hc)
  have hh : Exposed k Γ a b H := hq.sum_labels hc
  have hl (i : I) : P i * H i = H i := by
    rw [show H i = ∑ j, Q (i,j) from rfl, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (hcorner i).product_left j
  have hr (i : I) : H i * P i = H i := by
    rw [show H i = ∑ j, Q (i,j) from rfl, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (hcorner i).product_right j
  have hu (i : I) : IsUnit (1 - P i + H i) := (hcorner i).gram_unit
  obtain ⟨Δ, e, hi⟩ := hh.support_inverse hp hd (fun i => (ho i).idem) hl hr hu
  have ht := (hi.lift_left (hc.keep e)).mul (hq.keep e) ((hd.product hc).keep e)
  have he : (fun x : I × J => (1 - P x.1 + H x.1)⁻¹ * P x.1 * Q x) =
      fun x : I × J => normalizedProducts (P x.1) (restrictTo (P x.1) M) x.2 := by
    funext x
    rw [Matrix.mul_assoc, show P x.1 * Q x = Q x from (hcorner x.1).product_left x.2]
    rfl
  change Exposed k Δ (a ⊙ₕ c) b
    (fun x : I × J => (1 - P x.1 + H x.1)⁻¹ * P x.1 * Q x) at ht
  rw [he] at ht
  obtain ⟨Λ, f, hz⟩ := ht.normalize_trace ((hd.product hc).keep e)
  exact ⟨Λ, e.trans f, hz⟩

end Exposed
end
end Holant.Measurement

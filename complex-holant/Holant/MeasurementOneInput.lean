import Holant.MeasurementSlots
import Holant.Split

/-!
# Restriction of a one-copy spanning family

On each old sector the matrix units identify the first factor with a
full matrix algebra. Multiplication by the sector projector restricts
every exposed family in the algebra. The exposed exchange restricts
in the same way on two copies.
-/

namespace Holant
open Matrix
open scoped Kronecker
noncomputable section

namespace Measurement.Corners

variable {W B : Type} {D T : B → Type}
  [Fintype W] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]
  [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)]
  (S : Corners W (fun b => D b × T b))
  [Fintype B] [DecidableEq B] {k : Subfield ℂ} {Γ : Menu} {r : Bundle B} {w : Bundle W}

omit [DecidableEq B] in
theorem matched_swap (b : B) :
    S.matchPair b * (∑ c, S.partialSwap c) = S.partialSwap b := by
  rw [matchPair_eq, Matrix.mul_sum, Fintype.sum_eq_single b]
  · rw [partialSwap, into_mul, Matrix.one_mul]
  · intro c hc
    exact S.pairSpace.into_other (Ne.symm hc) _ _

theorem expose_swap (ht : Exposed k Γ r w (fun b => S.into b 1)) (hr : Copies k Γ r)
    (hx : Has k Γ (w ⊙ₕ w) (∑ b, S.partialSwap b)) :
    Exposed k Γ r (w ⊙ₕ w) S.partialSwap := by
  have hh : Exposed k Γ r (w ⊙ₕ w) S.matchPair := ht.tensor ht hr
  have he := hh.mul (Exposed.fixed hr hx) hr
  simp only [S.matched_swap] at he
  exact he

end Measurement.Corners

namespace MatrixSystem
open Measurement Classical

variable {A I : Type} [Fintype A] [DecidableEq A] {S : Subalgebra ℂ (Sq A)}
  (d : MatrixSystem S)

local instance : ∀ x, Nonempty (d.parts.W x) := d.parts.neW

theorem sector_letter (x : d.X) (M : Sq (d.D x)) :
    (d.sectorFrames.first x).repr M = d.into (Pi.single x M) := by
  induction M using Matrix.induction_on' with
  | h_zero => rw [map_zero, Pi.single_zero, map_zero]
  | h_add M N hm hn => rw [map_add, Pi.single_add, map_add, hm, hn]
  | h_std_basis i j z =>
    have he : single i j z = z • single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [he, map_smul, Pi.single_smul, map_smul]
    exact congrArg (z • ·) (d.sector_unit x i j)

theorem restrict_letter (x : d.X) {M : Sq A} (h : M ∈ S) :
    d.central x * M = (d.sectorFrames.first x).repr (d.alg ⟨M, h⟩ x) := by
  let L := d.alg ⟨M, h⟩
  have he : d.into L = M := by
    change (d.alg.symm (d.alg _)).val = _
    rw [d.alg.symm_apply_apply]
  refine Eq.trans (congrArg (d.central x * ·) he.symm) ?_
  rw [sector_letter, central, ← map_mul]
  congr 1
  funext y
  by_cases hy : y = x
  · subst y
    simp [L]
  · simp [Pi.single_eq_of_ne hy]

def letters {F : I → Sq A} (h : ∀ i, F i ∈ S) (x : d.X) (i : I) :=
  d.alg ⟨F i, h i⟩ x

theorem letters_span [Fintype I] {F : I → Sq A} (h : Spans F S) (x : d.X) :
    Submodule.span ℂ (Set.range (d.letters h.mem x)) = ⊤ := by
  apply eq_top_iff.mpr
  intro M _
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  let L : ∀ y, Sq (d.D y) := Pi.single x M
  obtain ⟨u, hu⟩ := h.rep (d.alg.symm L).property
  refine ⟨u, (d.sectorFrames.first x).injective ?_⟩
  have hr (i : I) : (d.sectorFrames.first x).repr (d.letters h.mem x i) =
      d.central x * F i := (d.restrict_letter x (h.mem i)).symm
  simp only [map_sum, map_smul, hr, ← Matrix.mul_smul, ← Matrix.mul_sum]
  change d.central x * blend F u = _
  rw [hu, d.restrict_letter x (d.alg.symm L).property]
  simp [L]

variable {k : Subfield ℂ} {Γ : Menu} {w : Bundle A} {a : Bundle I}
  {F : I → Sq A} {r : Bundle d.X}

theorem display_letters (ht : Exposed k Γ r w d.central)
    (h : Exposed k Γ a w F) (hf : ∀ i, F i ∈ S) :
    SectorDisplay k Γ r a w d.sectorFrames.first (d.letters hf) := by
  have he := ht.product h
  simp only [fun x i => d.restrict_letter x (hf i)] at he
  exact he

theorem expose_swaps (ht : Exposed k Γ r w d.central) (hr : Copies k Γ r)
    (hx : Has k Γ (w ⊙ₕ w) (d.exchange (fun _ => 1))) :
    Exposed k Γ r (w ⊙ₕ w) d.sectorFrames.partialSwap := by
  rw [d.exchange_eq_sum] at hx
  have he : Exposed k Γ r w (fun x => d.sectorFrames.into x 1) := by
    simp only [d.sector_identity]
    exact ht
  exact d.sectorFrames.expose_swap he hr hx

end MatrixSystem
end
end Holant

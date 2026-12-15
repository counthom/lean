import Holant.ResidualTravel

/-!
# Integral coordinates on the state graph

Choose a base state in each component and transport its lattice along one
path to each state. To test a single edge, append one common return path.
The two closed products in the base frame are integral and unimodular.
Their quotient is the desired matrix in the transported frames.
-/

namespace Holant.Residual
open Matrix Classical
noncomputable section

variable {S E D K : Type} [Field K] [Fintype D] [DecidableEq D]
  {src dst : E → S} {M : E → Matrix D D K} {O : ValuationSubring K}

theorem Unimodular.cancel {A B C : Matrix D D K} (hu : IsUnit B)
    (h : Unimodular O (A * B)) (g : Unimodular O (A * C)) :
    Unimodular O (B⁻¹ * C) := by
  have he : (A * B) * (B⁻¹ * C) = A * C := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc A, mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]
  rw [← he] at g
  have hh := h.inv.mul g
  rw [← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h.unit),
    Matrix.one_mul] at hh
  exact hh

def SpecialReturn (O : ValuationSubring K) (src dst : E → S) (M : E → Matrix D D K) :=
  ∀ s, ∃ es, Walk src dst s s es ∧ es ≠ [] ∧ UniformValue O (motion M es)

theorem SpecialReturn.scale (h : SpecialReturn O src dst M) {c : E → K} (hc : ∀ e, c e ≠ 0) :
    SpecialReturn O src dst (fun e => c e • M e) := by
  intro s
  obtain ⟨es, he, hn, hu⟩ := h s
  obtain ⟨z, hz, hh⟩ := motion.scale M hc es
  exact ⟨es, he, hn, by rw [hh]; exact hu.smul hz⟩

namespace Coherent
variable [Nonempty D] [IsAlgClosed K] (h : Coherent src dst M)
include h

theorem normalized_frames (hr : Recurrent src dst) (hd : ∀ e, (M e).det = 1)
    (hs : SpecialReturn O src dst M) :
    ∃ B : S → Matrix D D K, (∀ s, IsUnit (B s)) ∧
      ∀ e, Unimodular O ((B (dst e))⁻¹ * M e * B (src e)) := by
  have frames (o : S) :
      ∃ B : Matrix D D K, IsUnit B ∧ ∀ l, Walk src dst o o l →
        Unimodular O (B⁻¹ * motion M l * B) := by
    obtain ⟨es, he, hn, hu⟩ := hs o
    obtain ⟨B, hb, hv⟩ := h.base_frame hd he hn hu
    exact ⟨B, hb, fun _ hw => hv hw⟩
  choose A ha hv using frames
  choose p hp using hr.reachable
  let B (s : S) := motion M (p s) * A (hr.base s)
  have hu (e : E) : IsUnit (M e) := (isUnit_iff_isUnit_det _).mpr (by rw [hd]; exact isUnit_one)
  have hb (s : S) : IsUnit (B s) := (motion.unit hu _).mul (ha _)
  refine ⟨B, hb, fun e => ?_⟩
  let t := dst e
  let s := src e
  obtain ⟨q, hq⟩ := hr.reverse (hp t)
  have hh : hr.base s = hr.base t := hr.common e
  have h1 := hv _ _ ((hp t).append hq)
  have hx : Walk src dst (hr.base t) s (p s) := hh ▸ hp s
  have h2 := hv _ _ ((hx.append (.step e)).append hq)
  rw [motion.append] at h1
  rw [motion.append, motion.append, motion.single] at h2
  let U := (A (hr.base t))⁻¹ * motion M q
  have h3 : Unimodular O (U * B t) := by
    simpa only [U, B, Matrix.mul_assoc] using h1
  have h4 : Unimodular O (U * (M e * B s)) := by
    simpa only [U, B, hh, Matrix.mul_assoc] using h2
  rw [Matrix.mul_assoc]
  exact h3.cancel (hb t) h4

/-- The transition scalars can be absorbed in their individual words.
No hypothesis about the size or rank of the valuation group is needed. -/
theorem integral_transport (hr : Recurrent src dst) (hu : ∀ e, IsUnit (M e))
    (hs : SpecialReturn O src dst M) :
    ∃ (B : S → Matrix D D K) (c : E → K), (∀ s, IsUnit (B s)) ∧ (∀ e, c e ≠ 0) ∧
      ∀ e, Unimodular O ((B (dst e))⁻¹ * (c e • M e) * B (src e)) := by
  choose c hc hd using fun e => normalize_det (hu e)
  obtain ⟨B, hb, hv⟩ := normalized_frames (h.scale hc) hr hd (hs.scale hc)
  exact ⟨B, c, hb, hc, hv⟩

end Coherent
end
end Holant.Residual

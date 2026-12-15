import Holant.MeasurementRefined

/-!
# Finite ray systems on active first-factor corners

A pinned test may use arbitrary proof coordinates on a corner. An equality
of paired matrices remains an equality after applying the embedding to
both factors. This follows by applying a linear map to each matrix slice.
No individual representative has to be named.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {W D U I J G : Type} [Fintype W] [Fintype D] [Fintype U]

namespace TraceEmbedding
variable (E : TraceEmbedding D W)

theorem tensor_congr {X Y Z T : Sq D} (h : X ⊗ₖ Y = Z ⊗ₖ T) :
    E.repr X ⊗ₖ E.repr Y = E.repr Z ⊗ₖ E.repr T := by
  have he (i j : D) : X i j • Y = Z i j • T := by
    ext x y
    exact congrArg (fun M => M (i,x) (j,y)) h
  have hf (x y : W) : E.repr Y x y • X = E.repr T x y • Z := by
    ext i j
    have hh := congrArg (fun M => M x y) (congrArg E.repr (he i j))
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul] at hh
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, hh, mul_comm]
  ext ⟨i,x⟩ ⟨j,y⟩
  have hh := congrArg (fun M => M i j) (congrArg E.repr (hf x y))
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul] at hh
  rw [kroneckerMap_apply, kroneckerMap_apply, mul_comm, hh, mul_comm]

theorem tensor_presents [DecidableEq D] {X Y : I → Sq D} {V : G → RayMatrix D}
    (h : Set.range (fun i => X i ⊗ₖ Y i) \ {0} = Set.range (fun g => gateOf (V g))) :
    Presents (fun i => E.repr (X i) ⊗ₖ E.repr (Y i))
      (fun g => E.repr (V g).val ⊗ₖ E.repr ((V g)⁻¹).val) := by
  constructor
  · intro i
    by_cases hz : X i ⊗ₖ Y i = 0
    · left
      have hh := E.tensor_congr (hz.trans (zero_kronecker (0 : Sq D)).symm)
      simpa only [map_zero, zero_kronecker] using hh
    · have he : X i ⊗ₖ Y i ∈ Set.range (fun j => X j ⊗ₖ Y j) \ {0} := ⟨⟨i,rfl⟩, hz⟩
      rw [h] at he
      obtain ⟨g, hg⟩ := he
      exact Or.inr ⟨g, E.tensor_congr hg.symm⟩
  · intro g
    have he : gateOf (V g) ∈ Set.range (fun x => gateOf (V x)) := ⟨g,rfl⟩
    rw [← h] at he
    obtain ⟨i, hi⟩ := he.1
    exact ⟨i, E.tensor_congr hi⟩

end TraceEmbedding

variable {P : Sq D} {M : J → Sq D} {L : Matrix D U ℂ} {E : TraceEmbedding D W}

def displayedEntry (E : TraceEmbedding D W) (P : Sq D) (M : J → Sq D)
    (z : J × J) : Sq (W × W) :=
  E.repr (pairEntry P M z) ⊗ₖ E.repr (pairEntry P M z.swap)

namespace ScaledFrame
variable (h : ScaledFrame P M)
include h

theorem reconstruct (hp : L * Lᴴ = P) (z : J × J) :
    L * lettersIn L P M z * Lᴴ = pairEntry P M z := by
  have hl : P * pairEntry P M z = pairEntry P M z := by
    rw [pairEntry, ← Matrix.mul_assoc, readInverse, Matrix.mul_smul, h.toCorner.adjoint.left]
  have hr : pairEntry P M z * P = pairEntry P M z := by
    rw [pairEntry, Matrix.mul_assoc, h.right]
  rw [lettersIn, restrictGate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, hl,
    Matrix.mul_assoc, hp, hr]

variable [DecidableEq U]

theorem displayed_compression {k : Subfield ℂ} {Γ : Menu} {c : Bundle J} {w : Bundle W}
    (hf : Frame L) (hp : L * Lᴴ = P)
    (hl : Displays k Γ (c ⊙ₕ c) w E (pairEntry P M)) :
    Displays k Γ (c ⊙ₕ c) w (E.after (.coordinates L Lᴴ hf.eq)) (lettersIn L P M) := by
  apply Draw.without_change hl
  rintro ⟨z, x, y⟩
  exact congrArg (fun X => E.repr X x y) (h.reconstruct hp z).symm

theorem displayed_entries (hf : Frame L) (hp : L * Lᴴ = P)
    {G : Type} {V : G → RayMatrix U}
    (hr : Set.range (gatesIn L P M) \ {0} = Set.range (fun g => gateOf (V g))) :
    Presents (displayedEntry E P M)
      (fun g => E.repr (L * (V g).val * Lᴴ) ⊗ₖ E.repr (L * ((V g)⁻¹).val * Lᴴ)) := by
  have ht := (E.after (.coordinates L Lᴴ hf.eq)).tensor_presents
    (X := lettersIn L P M) (Y := fun z => lettersIn L P M z.swap) (V := V) hr
  have he (z : J × J) :
      (E.after (.coordinates L Lᴴ hf.eq)).repr (lettersIn L P M z) = E.repr (pairEntry P M z) :=
    congrArg E.repr (h.reconstruct hp z)
  simp_rw [he] at ht
  exact ht

theorem displayed_system [DecidableEq D] [Fintype J] [DecidableEq J] [Nonempty U]
    {k : Subfield ℂ} {Γ : Menu} {c : Bundle J} {w : Bundle W}
    (hn : P ≠ 0) (hf : Frame L) (hp : L * Lᴴ = P)
    (hl : Displays k Γ (c ⊙ₕ c) w E (pairEntry P M))
    (hc : Copies k Γ c) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (R : RaySystem G U),
      Presents (displayedEntry E P M)
        (fun g => E.repr (L * (R.U g).val * Lᴴ) ⊗ₖ E.repr (L * ((R.U g)⁻¹).val * Lᴴ)) := by
  have hu := h.displayed_compression hf hp hl
  have ht := hu.word_tests_spanning (hc.product hc) hq hk
    (h.letter_identity hn hf hp) (h.letter_span hn hf hp)
  obtain ⟨G, g, f, R, hr⟩ := h.system_of_letters hn hf hp ht
  exact ⟨G, g, f, R, h.displayed_entries hf hp hr⟩

end ScaledFrame
end
end Holant.Measurement

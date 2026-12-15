import Holant.MeasurementCompletion

/-!
# A simultaneous family of matrices in sector coordinates

The first label selects a matrix algebra. Extra label bundles are shared
by all sectors. Copying these labels implements restriction and both
matrix multiplications in the chosen coordinates.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {W B I J : Type} {D : B → Type} [Fintype W] [∀ b, Fintype (D b)]
  {k : Subfield ℂ} {Γ Δ : Menu} {a : Bundle I} {c : Bundle J} {w : Bundle W} {r : Bundle B}

def SectorDisplay (k : Subfield ℂ) (Γ : Menu) (r : Bundle B) (a : Bundle I) (w : Bundle W)
    (E : ∀ b, TraceEmbedding (D b) W) (M : ∀ b, I → Sq (D b)) : Prop :=
  Exposed k Γ (r ⊙ₕ a) w (fun z => (E z.1).repr (M z.1 z.2))

namespace SectorDisplay
variable {E : ∀ b, TraceEmbedding (D b) W} {M P : ∀ b, I → Sq (D b)}
  {N : ∀ b, J → Sq (D b)}

theorem keep (h : SectorDisplay k Γ r a w E M) (e : Extends k Γ Δ) :
    SectorDisplay k Δ r a w E M := Exposed.keep h e

theorem append [Fintype J] [DecidableEq J] (h : SectorDisplay k Γ r a w E M)
    (hc : Copies k Γ c) :
    SectorDisplay k Γ r (a ⊙ₕ c) w E (fun b x => M b x.1) :=
  (Exposed.lift_left h hc).on_labels (.symm (.assoc _ _ _))

theorem prepend [Fintype I] [DecidableEq I] (h : SectorDisplay k Γ r c w E N)
    (ha : Copies k Γ a) :
    SectorDisplay k Γ r (a ⊙ₕ c) w E (fun b x => N b x.2) :=
  (Exposed.lift_right h ha).on_labels
    (((Bundle.Perm.assoc r a c).symm.trans (.prod (.comm r a) (.refl _))).trans (.assoc _ _ _))

variable [Fintype B] [DecidableEq B]

theorem pin (h : SectorDisplay k Γ r a w E M) (hr : Copies k Γ r) (b : B) :
    Displays k Γ a w (E b) (M b) := Exposed.pin_first h hr b

variable [Fintype I] [DecidableEq I]

theorem mul (h : SectorDisplay k Γ r a w E M) (g : SectorDisplay k Γ r a w E P)
    (hr : Copies k Γ r) (ha : Copies k Γ a) :
    SectorDisplay k Γ r a w E (fun b i => M b i * P b i) := by
  simp only [SectorDisplay, TraceEmbedding.mul]
  exact Exposed.mul h g (hr.product ha)

theorem normalize_trace (h : SectorDisplay k Γ r a w E M)
    (hr : Copies k Γ r) (ha : Copies k Γ a) :
    ∃ Δ, Extends k Γ Δ ∧ SectorDisplay k Δ r a w E (fun b i => normalize (M b i)) := by
  obtain ⟨Δ, e, ht⟩ := Exposed.normalize_trace h (hr.product ha)
  simp only [TraceEmbedding.normalize] at ht
  exact ⟨Δ, e, ht⟩

variable [Fintype J] [DecidableEq J]

theorem restrict_both (h : SectorDisplay k Γ r c w E N)
    (hn : SectorDisplay k Γ r c w E (fun b j => (N b j)ᴴ))
    (hp : SectorDisplay k Γ r a w E P) (hr : Copies k Γ r)
    (ha : Copies k Γ a) (hc : Copies k Γ c) (ho : ∀ b i, Projection (P b i)) :
    SectorDisplay k Γ r (a ⊙ₕ c) w E (fun b => restricted (P b) (N b)) ∧
    SectorDisplay k Γ r (a ⊙ₕ c) w E (fun b x => (restricted (P b) (N b) x)ᴴ) := by
  have hu := hp.append hc
  have ht := ha.product hc
  constructor
  · exact (hu.mul (h.prepend ha) hr ht).mul hu hr ht
  · have he (b) (x : I × J) : (restricted (P b) (N b) x)ᴴ =
        P b x.1 * (N b x.2)ᴴ * P b x.1 := by
      simp only [restricted, restrictTo, conjTranspose_mul, (ho b x.1).hermitian,
        Matrix.mul_assoc]
    simp_rw [he]
    exact (hu.mul (hn.prepend ha) hr ht).mul hu hr ht

theorem pin_both (h : SectorDisplay k Γ r c w E N)
    (hn : SectorDisplay k Γ r c w E (fun b j => (N b j)ᴴ))
    (hp : SectorDisplay k Γ r a w E P) (hr : Copies k Γ r)
    (ha : Copies k Γ a) (hc : Copies k Γ c) (ho : ∀ b i, Projection (P b i))
    (b : B) (i : I) :
    Displays k Γ c w (E b) (restrictTo (P b i) (N b)) ∧
    Displays k Γ c w (E b) (fun j => (restrictTo (P b i) (N b) j)ᴴ) := by
  obtain ⟨hf, hg⟩ := h.restrict_both hn hp hr ha hc ho
  exact ⟨Exposed.pin_first (hf.pin hr b) ha i, Exposed.pin_first (hg.pin hr b) ha i⟩

end SectorDisplay
end
end Holant.Measurement

import Holant.MeasurementRegularCoordinates
import Holant.MeasurementInvolution

/-!
# The regular adjoint is physically available

The classical multiplication tensor is obtained from the trace tensor
and a supported Gram inverse. Conjugate that classical tensor and insert
the encoded unit on the output leg. Synthesizing the resulting columns
gives the joint adjoint family on the original physical type. The same
choice works on every later displayed family in the algebra.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {W I B : Type} [Fintype W] [Fintype I] {F : I → Sq W} {J : Sq I}
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {w : Bundle W}
  {G : B → Sq W} {b : Bundle B}

namespace Regular

def actionTensor (F : I → Sq W) (J : Sq I) (G : B → Sq W) : Matrix (B × I) I ℂ :=
  of fun z i => encode F J (G z.1 * F z.2) i

theorem action_formula (F : I → Sq W) (J : Sq I) (G : B → Sq W) :
    actionTensor F J G =
      (J * analysisMap F * synthesis (fun z : B × I => G z.1 * F z.2))ᵀ := by
  ext p i
  change (J *ᵥ analysisMap F *ᵥ flat (G p.1 * F p.2)) i = _
  rw [mulVec_mulVec]
  rfl

theorem action_admits [Fintype B] (h : Exposed k Γ a w F) (ha : Alphabet k Γ a)
    (hj : Admits k Γ a a J) (g : Exposed k Γ b w G) (hb : Alphabet k Γ b) :
    Admits k Γ (b ⊙ₕ a) a (actionTensor F J G) := by
  rw [action_formula]
  exact ((hj.mul h.analysis.admits).mul ((g.product h).synthesis (hb.pair ha))).transposed
    ha (hb.pair ha)

theorem tensor_admits (h : Exposed k Γ a w F) (ha : Alphabet k Γ a) (hj : Admits k Γ a a J) :
    Admits k Γ (a ⊙ₕ a) a (tensor F J) := action_admits h ha hj h ha

def sharpCoefficients [DecidableEq W] (F : I → Sq W) (J : Sq I) (G : B → Sq W) : Matrix B I ℂ :=
  of fun i j => ((left F J (G i))ᴴ *ᵥ encode F J 1) j

variable [DecidableEq W] [DecidableEq I]

theorem coefficients [ConjField k] [Fintype B] (h : Exposed k Γ a w F) (ha : Copies k Γ a)
    (hj : Admits k Γ a a J) (g : Exposed k Γ b w G) (hb : Alphabet k Γ b) :
    ∃ Δ, Extends k Γ Δ ∧ HasMap k Δ b a (sharpCoefficients F J G) := by
  have ht := action_admits h ha.alphabet hj g hb
  have hh := ht.table.conjugate ((hb.pair ha.alphabet).pair ha.alphabet.dual)
  obtain ⟨Δ, t, h₁, h₂⟩ := hj.table.together hh ha.over
  have hu : Draw k Δ a (encode F J 1) := by
    have he : analysisMap F *ᵥ flat 1 = fun i => (F i).trace := by
      funext i
      rw [analysis_apply, Matrix.mul_one]
    change Draw k Δ a (J *ᵥ analysisMap F *ᵥ flat 1)
    rw [he]
    exact Draw.applyRight (a := a) h₁ (h.trace.keep t)
  have he : Draw k Δ (b ⊙ₕ a) (fun z => sharpCoefficients F J G z.1 z.2) :=
    Draw.applyRight (a := a) h₂ hu
  refine ⟨Δ, t, ?_⟩
  apply Draw.without_change (Draw.join (i := a.dual)
    (by rw [Bundle.dual_dual]; exact he) ((ha.keep t).equality false false))
  rintro ⟨i,j⟩
  change (sharpCoefficients F J G * (1 : Sq I)) i j = sharpCoefficients F J G i j
  rw [Matrix.mul_one]

omit [DecidableEq I] in
theorem synthesize (h : Exposed k Γ a w F) (hj : HasMap k Γ b a (sharpCoefficients F J G)) :
    Exposed k Γ b w (fun i => blend F ((left F J (G i))ᴴ *ᵥ encode F J 1)) := by
  apply Draw.without_change (Draw.join (i := a) hj h)
  rintro ⟨i, x, y⟩
  simp only [blend, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

end Regular

variable [DecidableEq W] {S : Subalgebra ℂ (Sq W)}

/-- This is a uniform implementation property on all subsequent alphabets.
No extra name for a physical adjoint is part of the hypothesis. -/
def ImplementsDagger (k : Subfield ℂ) (Γ : Menu) (w : Bundle W) (d : MatrixSystem S) : Prop :=
  ∀ {Δ : Menu} {B : Type} [Fintype B] {b : Bundle B}, Extends k Γ Δ → Alphabet k Δ b →
    ∀ G : B → S, Exposed k Δ b w (fun i => (G i).val) →
      Adjoin k Δ (b ⊙ₕ ends w) (fun z => d.sharp (G z.1) z.2.1 z.2.2)

variable [DecidableEq I] [IsAlgClosed k] [ConjField k]

theorem Exposed.uniform_adjoint (h : Exposed k Γ a w F) (ha : Copies k Γ a)
    (hq : NoQ k Γ) (hs : Spans F S) (hf : TraceFaithful S) :
    ∃ d : MatrixSystem S, ImplementsDagger k Γ w d := by
  have hg : Admits k Γ a a (Regular.gram F) := h.analysis.admits.mul (h.synthesis ha.alphabet)
  obtain ⟨J, hj, hp, hv⟩ := hg.orth_inverse ha.over ha.alphabet
  have ht := hq.copied_triangle ha.over ha.alphabet ha.alphabet ha.alphabet
    (Regular.tensor_admits h ha.alphabet hv)
  obtain ⟨d, hd⟩ := Regular.sharp_model hs hf hj hp ht
  refine ⟨d, ?_⟩
  intro Δ B f b t hb G g Λ u
  have r := t.trans u
  obtain ⟨Θ, e, hc⟩ := Regular.coefficients (h.keep r) (ha.keep r) (hv.keep r)
    (g.keep u) (hb.keep u)
  have he (i : B) : blend F ((Regular.left F J (G i).val)ᴴ *ᵥ Regular.encode F J 1) =
      d.sharp (G i) := by
    rw [← hd]
    exact Regular.at_unit hs hf hj (d.sharp_mem _)
  have hh := Regular.synthesize (h.keep (r.trans e)) hc
  simp only [he] at hh
  exact ⟨Θ, e, hh⟩

/-- A positive matrix adjoint from the multiplication triangle alone.
It is defined by a product of simple matrix blocks and realized jointly
on the given alphabet, including any repeated or dependent letters. -/
theorem Exposed.positive_adjoint (h : Exposed k Γ a w F) (ha : Copies k Γ a)
    (hq : NoQ k Γ) (hs : Spans F S) (hf : TraceFaithful S) :
    ∃ (d : MatrixSystem S) (Δ : Menu), Extends k Γ Δ ∧
      Exposed k Δ a w (fun i => d.sharp ⟨F i, hs.mem i⟩) := by
  obtain ⟨d, hd⟩ := h.uniform_adjoint ha hq hs hf
  obtain ⟨Δ, t, he⟩ := (hd (.start ha.over) ha.alphabet (fun i => ⟨F i, hs.mem i⟩) h).realize ha.over
  exact ⟨d, Δ, t, he⟩

end
end Holant.Measurement

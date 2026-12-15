import Holant.UniformProgram
import Holant.StageStep

/-! # Bounds fixed by the program, independent of each input graph -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
open Network.Faces

namespace UniformProgram

def finish : {Γ : Menu} → {ps : List Port} → {ls : List LineType} → {d : ℕ} →
    UniformProgram k Γ ps ls d → Menu
  | _,_,_,_, @UniformProgram.leaf _ _ Δ _ _ _ _ _ => Δ
  | _,_,_,_, .split _ _ _ _ r => finish r
  | _,_,_,_, @UniformProgram.measure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r => finish r

def degree : {Γ : Menu} → {ps : List Port} → {ls : List LineType} → {d : ℕ} →
    UniformProgram k Γ ps ls d → ℕ → ℕ
  | _,_,_,_, .leaf _ _, m => m
  | _,_,_,_, .split _ _ _ _ r, m => r.degree (2*m)
  | _,_,_,_, @UniformProgram.measure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s _ _ r, m =>
      r.degree (2 * (Pairs.capacity s.Kind m * m))

theorem passage (p : UniformProgram k Γ ps ls d) : Passage k Γ p.finish ∧ NoQ k p.finish := by
  induction p with
  | leaf s _ => exact ⟨s.step,s.free⟩
  | split s _ _ _ _ ih => exact ⟨s.step.trans ih.1,ih.2⟩
  | measure s _ _ _ _ _ _ _ ih => exact ⟨s.step.trans ih.1,ih.2⟩

end UniformProgram
end Holant.Tower

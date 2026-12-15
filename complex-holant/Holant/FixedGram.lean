import Holant.SlotGram
import Holant.GraphOrdinary

/-!
# Normalized marginals are constant within a sector

Use the first reversed-trace test on the visible sectors only. The
identity is stated with a test matrix so that it applies also to
dependent families with different spaces on the remaining slots.
-/

open Matrix
noncomputable section
namespace Holant.Residual.SectorWords
open Classical Replica Layout
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {k : Subfield ℂ} {Γ : Menu}
    {F : SectorWords I X}

theorem Tests.first_ray (h : F.Tests) (i : I) (s : F.S i) (x y : F.At i s) :
    ∃ z : ℂ, F.rows i s y * (F.rows i s y)ᴴ = z • (F.rows i s x * (F.rows i s x)ᴴ) := by
  obtain ⟨J,f,L,t,m⟩ := (h.sites i s).first
  obtain ⟨a,e⟩ := m x
  obtain ⟨b,r⟩ := m y
  have p := jointRanges_of_unit_span
    (Submodule.sum_mem _ (fun j _ => Submodule.subset_span (m j))) (h.joint i s)
  have n : L a ≠ 0 := e.symm ▸ ((h.sites i s).full (h.joint i s) x).ne_zero
  rw [← r,← e]
  exact (t.proportional p n).2 b

theorem Tests.first_equal (h : F.Tests) (i : I) (Z : ∀ s, Sq (F.V i s)) (x y : X)
    (e : F.mark y i = F.mark x i) :
    (Z (F.mark y i) * slotGram (F.value y) i).trace * (slotGram (F.value x) i).trace =
      (Z (F.mark x i) * slotGram (F.value x) i).trace * (slotGram (F.value y) i).trace := by
  have f (s) (x y : F.At i s) :
      let a := F.rows i s x * (F.rows i s x)ᴴ
      let b := F.rows i s y * (F.rows i s y)ᴴ
      (Z s * b).trace * a.trace = (Z s * a).trace * b.trace := by
    obtain ⟨z,l⟩ := h.first_ray i s x y
    dsimp only
    rw [l,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
    ring
  have p (s) (y : F.At i s) :
      ((Z s * (F.rows i s y * (F.rows i s y)ᴴ)).trace,
        (F.rows i s y * (F.rows i s y)ᴴ).trace) =
      ((Z (F.mark y.val i) * slotGram (F.value y.val) i).trace,
        (slotGram (F.value y.val) i).trace) := by
    obtain ⟨y,rfl⟩ := y
    rfl
  have q := p _ ⟨y,e⟩
  have w := f _ ⟨x,rfl⟩ ⟨y,e⟩
  dsimp only at w
  rw [(Prod.mk.inj q).1,(Prod.mk.inj q).2] at w
  exact w

theorem Regular.first_equal (h : F.Regular) (d : F.Display k Γ)
    (i : I) (Z : ∀ s, Sq (F.V i s)) (x y : X) (e : F.mark y i = F.mark x i) :
    (Z (F.mark y i) * slotGram (F.value y) i).trace * (slotGram (F.value x) i).trace =
      (Z (F.mark x i) * slotGram (F.value x) i).trace * (slotGram (F.value y) i).trace :=
  (h.tests d).first_equal i (fun s => Z s.val) x y (Subtype.ext e)

end Holant.Residual.SectorWords

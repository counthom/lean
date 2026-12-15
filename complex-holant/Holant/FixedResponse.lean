import Holant.FixedGram

/-! # The matrix moment of a slot divided by the word mass -/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {t : Choice N} {c : Closed R N}

namespace Frozen

theorem mass_trace (y : Data R N) (i : X) (r : (N i).label.ι) (j : (N i).I) :
    (slotGram (row R N y i r) j).trace = (wordMass (y ⟨i,r⟩) : ℂ) := by
  let f := row R N y i r
  have e := axis_trace f j (1 : Sq _)
  have w : axis (D := letter R N i r) j 1 = 1 := by
    simpa using axis_scalar (W := letter R N i r) j 1
  rw [w,one_mulVec,Matrix.one_mul] at e
  erw [← e,wordMass,← (piece R N i r).place.sum_comp]
  simp [dotProduct,f,row,Complex.conj_mul']
  rfl

def signal (y : Data R N) (M : ArrayM) (i : X) (r : (N i).label.ι) (j : (N i).I) :=
  (localSum M (word R N i r j) * slotGram (row R N y i r) j).trace

def ratio (y : Data R N) (t : Choice N) (M : ArrayM) (z : Incidence R N) :=
  signal y M z.1 (t z.1) z.2 / (wordMass (y ⟨z.1,t z.1⟩) : ℂ)

theorem signal_eq (h : Minimum k k' Γ R N x y) (f : Regular y) (a : c.Admissible y t)
    (M : ArrayM) (i : X) (j : (N i).I) (r : (N i).label.ι)
    (l : (N i).sector r j = (N i).sector (t i) j) :
    signal y M i r j = wordMass (y ⟨i,r⟩) * ratio y t M ⟨i,j⟩ := by
  have n := wordMass_pos ((row_active y i _).mp (a.2 i))
  have g : (wordMass (y ⟨i,t i⟩) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr n.ne'
  by_cases z : row R N y i r = 0
  · have u : y ⟨i,r⟩ = 0 := not_ne_iff.mp (fun r' => (row_active y i r).mpr r' z)
    have q : rowAt (row R N y i r) j = 0 := by rw [z]; rfl
    simp [signal,slotGram,q,u,wordMass]
  have e := (f i).first_equal (h.display i) j
    (fun s => localSum M (wireAt N i j s)) ⟨t i,a.2 i⟩ ⟨r,z⟩ l
  change signal y M i r j * (slotGram (row R N y i (t i)) j).trace =
    signal y M i (t i) j * (slotGram (row R N y i r) j).trace at e
  rw [mass_trace,mass_trace] at e
  rw [ratio,← mul_div_assoc,eq_div_iff g]
  exact e.trans (mul_comm _ _)

end Frozen
end Holant.Layout.Network

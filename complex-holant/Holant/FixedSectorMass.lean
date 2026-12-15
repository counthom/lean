import Holant.FixedResponse

/-! # Localizing a moment test at one tagged edge sector -/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {t : Choice N} {c : Closed R N}

namespace Frozen

def weight (y : Data R N) (p : Piece R) (z : Incidence R N) : ℝ :=
  ∑ r : (N z.1).label.ι, if visit N z.1 r z.2 = p then wordMass (y ⟨z.1,r⟩) else 0

def subtotal (y : Data R N) (M : ArrayM) (p : Piece R) (z : Incidence R N) : ℂ :=
  ∑ r : (N z.1).label.ι, if visit N z.1 r z.2 = p then signal y M z.1 r z.2 else 0

theorem subtotal_off (y : Data R N) (M : ArrayM) (p : Piece R) (z : Incidence R N)
    (n : (address R N z).1 ≠ p.1) : subtotal y M p z = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right (fun g => n (congrArg Sigma.fst g))

theorem weight_pos (a : c.Admissible y t) (p : Piece R) (z : Incidence R N)
    (e : visit N z.1 (t z.1) z.2 = p) : 0 < weight y p z := by
  refine Finset.sum_pos' (fun r _ => ?_) ⟨t z.1,Finset.mem_univ _,?_⟩
  · split
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact le_rfl
  rw [ite_eq_left e]
  exact wordMass_pos ((row_active y z.1 _).mp (a.2 _))

theorem subtotal_on (h : Minimum k k' Γ R N x y) (f : Regular y) (a : c.Admissible y t)
    (M : ArrayM) (p : Piece R) (z : Incidence R N) (e : visit N z.1 (t z.1) z.2 = p) :
    subtotal y M p z = weight y p z * ratio y t M z := by
  rw [subtotal,weight,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  split
  next b => exact signal_eq h f a M _ _ r (eq_of_heq (Sigma.mk.inj (b.trans e.symm)).2)
  rw [Complex.ofReal_zero,zero_mul]

theorem localized (h : Minimum k k' Γ R N x y) (M : ArrayM) (p : Piece R) :
    ∑ z, subtotal y M p z = 0 := by
  obtain ⟨B,hB⟩ := assign_test (W := localType R) (fun u =>
    if u = p then localSum M (fresh (localType R) u) else 0)
  have w (i : X) (r : (N i).label.ι) (j : (N i).I) : signal y B i r j =
      if visit N i r j = p then signal y M i r j else 0 := by
    let a := fresh (localType R) (visit N i r j)
    change (localSum B (a.side ((N i).sign j)) * slotGram (row R N y i r) j).trace =
      if visit N i r j = p then
        (localSum M (a.side ((N i).sign j)) * slotGram (row R N y i r) j).trace else 0
    cases (N i).sign j <;> by_cases q : visit N i r j = p <;>
      simp [a,dual_local,hB,q]
  obtain ⟨_,u⟩ := h.transport
  have g := u.separate B
  rw [Fintype.sum_sigma] at g
  rw [Fintype.sum_sigma,← g]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [subtotal]
  refine (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (j : (N i).I) (r : (N i).label.ι) =>
      if visit N i r j = p then signal y M i r j else 0)).trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  erw [(piece R N i r).moment_eq B (y ⟨i,r⟩)]
  exact Finset.sum_congr rfl fun j _ => (w i r j).symm

end Frozen
end Holant.Layout.Network

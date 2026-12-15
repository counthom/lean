import Holant.FixedSectorMass

/-! # Cancellation of the normalized moments at the two incidences -/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {t : Choice N} {c : Closed R N}

namespace Frozen

omit [Fintype E] [Fintype X] in
theorem address_at (c : Closed R N) (d : E × Bool) :
    address R N (c.equiv.symm d) = d := c.equiv.apply_symm_apply _

theorem at_ends (h : Minimum k k' Γ R N x y) (c : Closed R N) (M : ArrayM) (p : Piece R) :
    subtotal y M p (c.equiv.symm (p.1,true)) +
    subtotal y M p (c.equiv.symm (p.1,false)) = 0 := by
  have g := localized h M p
  rw [← c.equiv.symm.sum_comp,Fintype.sum_prod_type] at g
  rw [Fintype.sum_eq_single p.1] at g
  · rwa [Fintype.sum_bool] at g
  intro e l
  exact Finset.sum_eq_zero fun b _ => subtotal_off _ _ _ _ (by rw [address_at]; exact l)

theorem scalar_test (y : Data R N) :
    ∃ B, ∀ (p : Piece R) (z : Incidence R N), subtotal y B p z =
      if (address R N z).2 then (weight y p z : ℂ) else -(weight y p z : ℂ) := by
  obtain ⟨B,hB⟩ := assign_test (W := localType R) (fun _ => 1)
  have f (i : X) (r : (N i).label.ι) (j : (N i).I) : signal y B i r j =
      if (N i).sign j then (wordMass (y ⟨i,r⟩) : ℂ) else -(wordMass (y ⟨i,r⟩) : ℂ) := by
    change (localSum B ((fresh (localType R) (visit N i r j)).side ((N i).sign j)) *
      slotGram (row R N y i r) j).trace = _
    cases (N i).sign j <;> simp [dual_local,hB] <;> exact mass_trace y i r j
  refine ⟨B,?_⟩
  rintro p ⟨i,j⟩
  simp only [subtotal,weight,address,Complex.ofReal_sum,f]
  cases (N i).sign j <;> simp only [Bool.false_eq_true,ite_true,ite_false,← Finset.sum_neg_distrib] <;>
    refine Finset.sum_congr rfl fun r _ => ?_ <;> split <;> simp

theorem equal (h : Minimum k k' Γ R N x y) (c : Closed R N) (p : Piece R) :
    (weight y p (c.equiv.symm (p.1,true)) : ℂ) =
    (weight y p (c.equiv.symm (p.1,false)) : ℂ) := by
  obtain ⟨B,b⟩ := scalar_test y
  have g := at_ends h c B p
  simp only [b,address_at,Bool.false_eq_true,ite_true,ite_false] at g
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact g)

omit [Fintype E] [Fintype X] in
theorem visit_at (c : Closed R N) (t : Choice N) (d : E × Bool) :
    visit N (c.equiv.symm d).1 (t (c.equiv.symm d).1) (c.equiv.symm d).2 =
      ⟨d.1,c.chosen t d⟩ := by
  obtain ⟨z,rfl⟩ := c.equiv.surjective d
  rw [Equiv.symm_apply_apply]
  change visit N z.1 (t z.1) z.2 = ⟨_,c.byEdge (D := fun e => (R e).sectors.I)
    (atPort t) (address R N z)⟩
  erw [c.byEdge_apply (D := fun e => (R e).sectors.I) (atPort t) z]
  rfl

theorem cancel (h : Minimum k k' Γ R N x y) (f : Regular y) (a : c.Admissible y t)
    (M : ArrayM) (e : E) :
    ratio y t M (c.equiv.symm (e,true)) + ratio y t M (c.equiv.symm (e,false)) = 0 := by
  let p : Piece R := ⟨e,c.chosen t (e,true)⟩
  have s (b : Bool) : let z := c.equiv.symm (e,b)
      visit N z.1 (t z.1) z.2 = p := by
    dsimp only
    rw [visit_at]
    cases b
    · rw [← a.1 e]
    rfl
  have l := at_ends h c M p
  change subtotal y M p (c.equiv.symm (e,true)) + subtotal y M p (c.equiv.symm (e,false)) = 0 at l
  have eq := equal h c p
  erw [subtotal_on h f a M _ _ (s true),subtotal_on h f a M _ _ (s false),eq,← mul_add] at l
  exact (mul_eq_zero.mp l).resolve_left (Complex.ofReal_ne_zero.mpr (weight_pos a _ _ (s false)).ne')

end Frozen
end Holant.Layout.Network

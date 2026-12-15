import Holant.FixedReturns

/-!
# Actual invertible returns on a tagged balanced list

An open determinant condition on the closing matrix extracts an actual
drawing from the adjoint in the diagram cone. The anchor stays fixed.
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

theorem close_unit {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    {a : Bundle A} {b : Bundle B} {Γ : Menu} {M : Matrix A B ℂ}
    (h : ConeMap ⊤ Γ b a Mᴴ) (u : IsUnit (M * Mᴴ)) :
    ∃ L, HasMap ⊤ Γ b a L ∧ IsUnit (M * L) := by
  let T (f : B × A → ℂ) := Matrix.of fun i j => f (i,j)
  have p : PolyFn id (fun f => (M * T f).det) := by
    refine PolyFn.det fun i j => ?_
    exact PolyFn.sum (v := fun (f : B × A → ℂ) k => M i k * f (k,j))
      fun k => (PolyFn.const _ _).mul (PolyFn.var id (k,j))
  by_contra v
  apply ((Matrix.isUnit_iff_isUnit_det _).mp u).ne_zero
  refine p.zero h ?_
  rintro _ (rfl|⟨f,l,z,rfl⟩)
  · change (M * (0 : Matrix B A ℂ)).det = 0
    rw [Matrix.mul_zero,det_zero]
  have e : (M * T f).det = 0 := by
    by_contra n
    exact v ⟨T f,l,(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr n)⟩
  change (M * (z • T f)).det = 0
  rw [Matrix.mul_smul,det_smul,e,mul_zero]

end Holant.Layout

namespace Holant.Layout.Network.Frozen
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {t : Choice N} {c : Closed R N}

def site (t : Choice N) (z : Incidence R N) : Site × Bool :=
  (namedSite (localType R) (visit N z.1 (t z.1) z.2),(N z.1).sign z.2)

omit [Fintype X] in
theorem site_inj (c : Closed R N) (t : Choice N) : Function.Injective (site t) := by
  intro i j e
  have a := distinct (W := localType R) (congrArg Prod.fst e)
  exact c.injective (Prod.ext (congrArg Sigma.fst a) (congrArg (fun z : Site × Bool => z.2) e))

theorem tagged (c : Closed R N) (t : Choice N) (z : Data R (pin t)) :
    Tagged (catalogue z) := by
  apply Tagged.of_nodup
  apply Multiset.coe_nodup.mp
  rw [catalogue,named,listed_counts]
  have e := nodup_sum (site_inj c t)
  rw [Fintype.sum_sigma] at e
  rw [Fintype.sum_sigma]
  refine Eq.mpr (congrArg Multiset.Nodup (Finset.sum_congr rfl fun i _ => ?_)) e
  change (∑ _ : Unit, portsOf (piece R N i (t i)).slots) = _
  rw [Fintype.sum_unique,Packing.ports]
  refine Finset.sum_congr rfl fun j _ => ?_
  change portsOf ((small R ((N i).edge j) ((N i).sector (t i) j)).side ((N i).sign j)) = _
  unfold site
  dsimp only
  cases (N i).sign j <;> rfl

end Holant.Layout.Network.Frozen

import Holant.InputNetwork

/-! # The unlabelled source and its simultaneous balanced limit -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}

abbrev Limit (x y : State W G) := InOrbit (wires W G) x y
abbrev Balanced (y : State W G) := BalancedList (catalogue y)

theorem minimum (x : State W G) : ∃ y, Limit x y ∧ Balanced y := by
  obtain ⟨y,h,g⟩ := indexed_minimum (wires W G) x
  refine ⟨y,h,balanced_iff.mpr fun M => ?_⟩
  rw [catalogue,named,total_listed]
  exact g M

def location (W : E → Tower.Port) (G : X → Ports E) (p : Addr G) : Site × Bool :=
  (namedSite (localType (edges W)) ⟨(atEdge G p).1,()⟩,(atEdge G p).2)

omit [Fintype X] in
theorem location_inj (c : Closed G) : Function.Injective (location W G) := by
  intro i j e
  have he := distinct (W := localType (edges W)) (congrArg Prod.fst e)
  exact c.injective (Prod.ext (congrArg Sigma.fst he) (congrArg (fun z : Site × Bool => z.2) e))

theorem catalogue_tagged (c : Closed G) (x : State W G) : Tagged (catalogue x) := by
  apply Tagged.of_nodup
  apply Multiset.coe_nodup.mp
  rw [catalogue,named,listed_counts]
  have e := nodup_sum (location_inj (W := W) c)
  rw [Fintype.sum_sigma] at e
  rw [Fintype.sum_sigma]
  refine Eq.mpr (congrArg Multiset.Nodup (Finset.sum_congr rfl fun i _ => ?_)) e
  change (∑ _ : Unit, portsOf (panelAt W G i).slots) = _
  rw [Fintype.sum_unique,Packing.ports]
  refine Finset.sum_congr rfl fun j _ => ?_
  change portsOf ((tag W ((G i).edge j)).side ((G i).sign j)) = _
  unfold location atEdge
  dsimp only
  cases (G i).sign j <;> rfl

theorem Balanced.stable (h : Balanced y) (c : Closed G) : StableCones ⊤ (catalogue y) :=
  typed_replica ((catalogue_tagged c y).all h) ⊤

theorem Limit.value (h : Limit x y) (c : Closed G) : closedValue y = closedValue x := by
  have m : Network.Closed (edges W) (nodes W G) := c
  have h₀ : actOn (wires W G) y (Change.compact 1) = y := by
    funext i
    rw [actOn,Change.run_eq,Change.compact_matrix,rho_one,one_mulVec]
  have g : numerical y (fun _ => ()) = Network.value y (fun _ => ()) := by
    have e := value_move m y (Change.compact 1) (fun _ => ())
    rw [h₀] at e
    exact e
  rw [← value_eq,← value_eq,← g]
  apply (poly_value _).equal (.const _ _) h
  rintro _ ⟨u,rfl⟩
  exact value_move m x u _

theorem nonzero_at (u : closedValue x ≠ 0) (i : X) : tensor x i ≠ 0 := by
  intro hz
  apply u
  unfold closedValue contraction
  exact Finset.sum_eq_zero fun _ _ => Finset.prod_eq_zero (Finset.mem_univ i)
    (congrFun hz _)

end Holant.Layout.Compression

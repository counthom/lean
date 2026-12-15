import Holant.PortCounts

/-! # One site of each sign per edge, even at a self-loop -/

noncomputable section
namespace Holant.Layout.Network
open Classical Replica

variable {E X : Type} (R : E → Edge) (N : X → Node R)

abbrev Incidence := Σ x, (N x).I
def address (i : Incidence R N) := ((N i.1).edge i.2,(N i.1).sign i.2)

variable [Fintype E] [Fintype X]

def location : Incidence R N ⊕ X × Bool → Site × Bool
  | .inl i => (namedSite (domain R N) (.inl (address R N i).1),(address R N i).2)
  | .inr i => (namedSite (domain R N) (.inr i.1),i.2)

theorem location_inj (h : Function.Injective (address R N)) : Function.Injective (location R N) := by
  rintro (i|i) (j|j) e
  · have u := distinct (W := domain R N) (congrArg Prod.fst e)
    exact congrArg Sum.inl (h (Prod.ext (Sum.inl.inj u) (congrArg (fun z : Site × Bool => z.2) e)))
  · have u := distinct (W := domain R N) (congrArg Prod.fst e)
    cases u
  · have u := distinct (W := domain R N) (congrArg Prod.fst e)
    cases u
  have u := distinct (W := domain R N) (congrArg Prod.fst e)
  exact congrArg Sum.inr (Prod.ext (Sum.inr.inj u) (congrArg (fun z : Site × Bool => z.2) e))

theorem site_count (x : X) (i : (N x).I) :
    portsOf (boundary R N x i) = {location R N (.inl ⟨x,i⟩)} := by
  simp only [boundary,location,address]
  cases (N x).sign i <;> rfl

theorem label_count (x : X) :
    portsOf (ends (alphabet R N x)) = ∑ b, ({location R N (.inr (x,b))} : Multiset _) := by
  rw [Fintype.sum_bool]
  rfl

theorem tagged (h : Function.Injective (address R N)) (y : Data R N) :
    Tagged (Vertex.tables (vertices R N) y) := by
  apply Tagged.of_nodup
  apply Multiset.coe_nodup.mp
  rw [Vertex.tables,listed_counts]
  have e := nodup_sum (location_inj R N h)
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,← Finset.sum_add_distrib] at e
  refine Eq.mpr (congrArg Multiset.Nodup (Finset.sum_congr rfl fun x _ => ?_)) e
  change portsOf ((panel R N x).slots ⊙ₕ ends (alphabet R N x)) = _
  rw [ports_pair,Packing.ports,label_count]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => site_count R N x i)

end Holant.Layout.Network

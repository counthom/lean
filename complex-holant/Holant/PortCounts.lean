import Holant.GraphVertices

/-! # The multiplicity of each signed site in a packed list -/

noncomputable section
namespace Holant.Layout
open Classical Replica

variable {A B I : Type} {W : I → Type} {w : ∀ i, Bundle (W i)}

def portsOf (a : Bundle A) : Multiset (Site × Bool) :=
  ((ports a).map (fun p => (p.site,p.pos)) : List (Site × Bool))

theorem ports_pair (a : Bundle A) (b : Bundle B) :
    portsOf (a ⊙ₕ b) = portsOf a + portsOf b := by
  simp [portsOf,ports,Port.left,Port.right,Function.comp_def]

theorem ports_mark {X : Type} (a : Bundle A) (f : X → A) :
    portsOf a = (Layout.marks a f).map (fun r => (r.site,r.sign)) := by
  induction a with
  | empty => rfl
  | atom => rfl
  | pair a b ha hb =>
    rw [ports_pair,Layout.marks,Multiset.map_add,ha (fun x => (f x).1),hb (fun x => (f x).2)]

theorem map_multi {A B : Type*} (f : A → B) (v : I → Multiset A) (s : Finset I) :
    (∑ i ∈ s, v i).map f = ∑ i ∈ s, (v i).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s e h => rw [Finset.sum_insert e,Finset.sum_insert e,Multiset.map_add,h]

variable [Fintype I]

theorem Packing.ports (p : Packing w) : portsOf p.slots = ∑ i, portsOf (w i) := by
  rw [ports_mark _ (fun x => p.place (id x)),p.law id,map_multi]
  exact Finset.sum_congr rfl fun i _ => (ports_mark _ _).symm

theorem port_count (Γ : Menu) :
    (Replica.marks Γ : Multiset (Site × Bool)) = (Γ.map (fun t => portsOf t.slots)).sum := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih =>
    rw [Replica.marks,List.flatMap_cons,← Multiset.coe_add,List.map_cons,List.sum_cons,← ih]
    rfl

theorem listed_counts (T : I → Table) :
    (Replica.marks (listed T) : Multiset (Site × Bool)) = ∑ i, portsOf (T i).slots := by
  rw [port_count,listed,List.map_ofFn,List.sum_ofFn]
  exact (Fintype.equivFin I).symm.sum_comp (fun i => portsOf (T i).slots)

theorem nodup_sum {B : Type*} {f : I → B} (h : Function.Injective f) :
    (∑ i, ({f i} : Multiset B)).Nodup := by
  have v := (Multiset.nodup_map_iff_of_injective h).mpr (Finset.univ (α := I)).nodup
  rw [← Finset.sum_multiset_singleton,map_multi] at v
  simpa only [Multiset.map_singleton] using v

end Holant.Layout

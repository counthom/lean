import Holant.LabelBalance
import Holant.OrbitMinimum

/-!
# Taking one minimum of an indexed list of sector words

Indices are retained even if the corresponding tables coincide. This
avoids any ambiguity about the multiplicities in the moment equations.
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica

variable {I : Type} [Fintype I] {U : I → Type} {u : ∀ i, Bundle (U i)}

def listed (T : I → Table) : Menu :=
  List.ofFn (fun j => T ((Fintype.equivFin I).symm j))

theorem mem_listed {t : Table} {T : I → Table} : t ∈ listed T ↔ ∃ i, T i = t := by
  rw [listed,List.mem_ofFn]
  exact ⟨fun ⟨i,h⟩ => ⟨_,h⟩,fun ⟨i,h⟩ => ⟨Fintype.equivFin I i,by simpa using h⟩⟩

theorem total_listed (T : I → Table) (M : ArrayM) :
    total (listed T) M = ∑ i, moment M (T i) := by
  rw [total,listed,List.map_ofFn,List.sum_ofFn]
  exact (Fintype.equivFin I).symm.sum_comp (fun i => moment M (T i))

theorem index_listed (T : I → Table) :
    ∃ e : I ≃ Fin (listed T).length, ∀ i, (listed T).get (e i) = T i := by
  refine ⟨(Fintype.equivFin I).trans (finCongr (by simp [listed])),fun i => ?_⟩
  simp [listed]
  change T ((Fintype.equivFin I).symm ((Fintype.equivFin I) i)) = _
  simp

def transport {t r : Table} (e : t = r) (v : t.ι → ℂ) : r.ι → ℂ := e ▸ v

theorem transport_poly {Γ : Menu} {t : Table} {i : Fin Γ.length} (e : Γ.get i = t)
    (j : t.ι) : PolyFn (coords Γ) (fun v => transport e (v i) j) := by
  subst t
  exact PolyFn.var (coords Γ) ⟨i,j⟩

theorem transport_move {t r : Table} (e : t = r) (g : Change) :
    transport e (g.apply t) = g.apply r := by subst r; rfl

theorem transport_moment {t r : Table} (e : t = r) (M : ArrayM) (v : t.ι → ℂ) :
    moment M (tab r.slots (transport e v)) = star v ⬝ᵥ (localSum M t.slots *ᵥ v) := by
  subst r
  exact table_moment _ v _

abbrev Tensors (U : I → Type) := ∀ i, U i → ℂ
def cells (y : Tensors U) (t : Σ i, U i) := y t.1 t.2
def actOn (u : ∀ i, Bundle (U i)) (y : Tensors U) (g : Change) : Tensors U :=
  fun i => g.run (u i) (y i)

def InOrbit (u : ∀ i, Bundle (U i)) (x y : Tensors U) : Prop :=
  y ∈ zClosure cells (Set.range (actOn u x))

theorem indexed_minimum (u : ∀ i, Bundle (U i)) (x : Tensors U) :
    ∃ y : Tensors U, InOrbit u x y ∧
      ∀ M : ArrayM, ∑ i, moment M (tab (u i) (y i)) = 0 := by
  let T (i : I) := tab (u i) (x i)
  let Γ := listed T
  obtain ⟨e,he⟩ := index_listed T
  obtain ⟨v,hv,_,b⟩ := numerical_minimum Γ
  let F (z : Values Γ) : Tensors U := fun i => transport (he i) (z (e i))
  refine ⟨F v,zClosure_map (c := coords Γ) (F := F) ?_ hv ?_,fun M => ?_⟩
  · exact fun t => transport_poly (Γ := Γ) (he t.1) t.2
  · rintro _ ⟨g,rfl⟩
    exact mem_zClosure ⟨g,funext fun i => (transport_move (he i) g).symm⟩
  have hb := b.total_zero M
  rw [total_changed,← e.sum_comp] at hb
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hb
  exact transport_moment (he i) M _

end Holant.Layout

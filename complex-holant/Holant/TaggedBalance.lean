import Holant.ReplicaTests
import Holant.TypedReplica

/-!
# From a single pair of incidences to every replica

The hypothesis is a property of the slots alone. It allows a missing
incidence, in which case balance forces the other marginal to vanish.
-/

noncomputable section
namespace Holant.Replica
open Classical

variable {Γ : Menu} {m : ℕ}

def Reading.tag (p : Reading) : Site × Bool := (p.site,p.pos)

def marks (Γ : Menu) : List (Site × Bool) :=
  Γ.flatMap fun t => (ports t.slots).map (fun p => (p.site,p.pos))

def Tagged (Γ : Menu) : Prop := ∀ s : Site × Bool,
  ((marks Γ).filter (fun t => decide (t = s))).length ≤ 1

theorem readings_marks (Γ : Menu) : (readings Γ).map Reading.tag = marks Γ := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih =>
    simp only [marks,readings,List.flatMap_cons,List.map_append,List.map_map] at *
    rw [ih]
    rfl

def pick (l : List Reading) (s : Site) (b : Bool) :=
  l.filter fun r => decide (r.tag = (s,b))

theorem Tagged.unique (h : Tagged Γ) (s : Site) (b : Bool) :
    (pick (readings Γ) s b).length ≤ 1 := by
  have he := h (s,b)
  rw [← readings_marks,List.filter_map,List.length_map] at he
  exact he

theorem isolate (M : ArrayM) (l : List Reading) (s : Site) :
    (l.map (Reading.signed (spot s (M s)))).sum =
      ((pick l s true).map (Reading.val M)).sum -
      ((pick l s false).map (Reading.val M)).sum := by
  induction l with
  | nil => simp [pick]
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases h : s = p.site
    · subst s
      cases he : p.pos <;>
        simp [pick,Reading.signed,Reading.val,Reading.tag,sign,he] <;> ring
    simp [pick,Reading.signed,Reading.val,Reading.tag,spot_other h,p.zero,Ne.symm h]

theorem single_sum_product (l : List Reading) (hl : l.length ≤ 1)
    (hm : 0 < m) (M : Fin m → ArrayM) :
    (l.map (fun p => ∏ t, p.val (M t))).sum =
      ∏ t, (l.map (Reading.val (M t))).sum := by
  cases l with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact (Finset.prod_eq_zero (Finset.mem_univ (⟨0,hm⟩ : Fin m)) rfl).symm
  | cons p l =>
    cases l with
    | nil => simp
    | cons => simp at hl

def pay (F : Reading → ℂ) (s : Site) (r : Reading) :=
  if s = r.site then sign r.pos * F r else 0

theorem pay_sum (F : Reading → ℂ) (l : List Reading) (s : Site) :
    (l.map (pay F s)).sum = ((pick l s true).map F).sum - ((pick l s false).map F).sum := by
  induction l with
  | nil => simp [pick]
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases h : s = p.site
    · subst s
      cases he : p.pos <;> simp [pay,pick,Reading.tag,sign,he] <;> ring
    simp [pay,pick,Reading.tag,h,Ne.symm h]

theorem sum_sites (F : Reading → ℂ) (l : List Reading) :
    ∃ S : Finset Site, (l.map fun r => sign r.pos * F r).sum =
      ∑ s ∈ S, (l.map (pay F s)).sum := by
  let S := (l.map Reading.site).toFinset
  refine ⟨S,?_⟩
  have he (r : Reading) (h : r ∈ l) : r.site ∈ S :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)
  clear_value S
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    rw [← ih (fun r hr => he _ (List.mem_cons_of_mem _ hr))]
    simp [pay,he _ List.mem_cons_self]

theorem Tagged.all (ht : Tagged Γ) (hb : BalancedList Γ) : AllBalanced Γ := by
  intro m hm
  apply product_suffices hm
  intro M N hn
  rw [hn.total]
  let F (r : Reading) := ∏ t, r.val (M t)
  obtain ⟨S,hs⟩ := sum_sites F (readings Γ)
  refine hs.trans (Finset.sum_eq_zero fun s _ => ?_)
  rw [pay_sum,sub_eq_zero]
  have he (t : Fin m) :
      ((pick (readings Γ) s true).map (Reading.val (M t))).sum =
      ((pick (readings Γ) s false).map (Reading.val (M t))).sum := by
    have h := hb.total_zero (spot s (M t s))
    rwa [total_readings,isolate (M t),sub_eq_zero] at h
  unfold F
  rw [single_sum_product _ (ht.unique _ _) hm M,single_sum_product _ (ht.unique _ _) hm M]
  exact Finset.prod_congr rfl fun t _ => he t

end Holant.Replica

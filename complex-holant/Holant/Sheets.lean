import Holant.OrbitField

/-!
# Grouping equal ports across copies

The new port for a type A carries the entire function Fin m → A.
Fresh numerical names distinguish different original types even when
their sets of assignments are indistinguishable as Lean types.
-/

noncomputable section
namespace Holant.Replica
open Classical

variable {Γ : Menu} {A B : Type} {a : Bundle A} {b : Bundle B}

theorem mem_used (a : Bundle A) (s : Site) :
    s ∈ used a ↔ a.uses s.ι s.name := by
  induction a with
  | empty => simp [used,Bundle.uses]
  | @atom I n _ _ _ =>
    obtain ⟨J,m,_,_⟩ := s
    simp [used,Bundle.uses]
  | pair a b ha hb => simp [used,Bundle.uses,ha,hb]

theorem mem_sites (Γ : Menu) (s : Site) : s ∈ sites Γ ↔ Γ.uses s.ι s.name := by
  simp only [sites,Finset.mem_biUnion,List.mem_toFinset,mem_used,Menu.uses]

def color (Γ : Menu) (s : Site) : ℕ :=
  if h : s ∈ sites Γ then (Fintype.equivFin ↥(sites Γ) ⟨s,h⟩).val else 0

theorem color_inj {s t : Site} (hs : s ∈ sites Γ) (ht : t ∈ sites Γ)
    (h : color Γ s = color Γ t) : s = t := by
  simp only [color,dite_eq_left hs,dite_eq_left ht] at h
  exact congrArg Subtype.val ((Fintype.equivFin ↥(sites Γ)).injective (Fin.ext h))

def groupedSite (Γ : Menu) (m : ℕ) (s : Site) : Site := ⟨Fin m → s.ι,color Γ s⟩

/-- The slots in the new bundle, with the bijection reading its m sheets. -/
structure Sheets (m : ℕ) (A : Type) where
  ι : Type
  slots : Bundle ι
  read : ι ≃ (Fin m → A)

variable {m : ℕ}

def joinRead (m : ℕ) (A B : Type) :
    ((Fin m → A) × (Fin m → B)) ≃ (Fin m → A × B) :=
  (Equiv.arrowProdEquivProdArrow _ (fun _ => A) (fun _ => B)).symm

def Sheets.pair (p : Sheets m A) (q : Sheets m B) : Sheets m (A × B) :=
  ⟨p.ι × q.ι,p.slots ⊙ₕ q.slots,(p.read.prodCongr q.read).trans (joinRead _ _ _)⟩

def Sheets.dual (p : Sheets m A) : Sheets m A := ⟨p.ι,p.slots.dual,p.read⟩

def sheets (Γ : Menu) (m : ℕ) : {A : Type} → Bundle A → Sheets m A
  | _, .empty => ⟨Unit,.empty,(Equiv.arrowPUnitEquivPUnit _).symm⟩
  | _, @Bundle.atom I n b _ _ =>
    ⟨Fin m → I,.atom _ (color Γ ⟨I,n⟩) b,Equiv.refl _⟩
  | _, .pair a b => (sheets Γ m a).pair (sheets Γ m b)

theorem sheets_dual (Γ : Menu) (m : ℕ) (a : Bundle A) :
    sheets Γ m a.dual = (sheets Γ m a).dual := by
  induction a with
  | empty | atom => rfl
  | pair a b ha hb => rw [Bundle.dual_pair,sheets,ha,hb]; rfl

def purePower (m : ℕ) (x : A → ℂ) (i : Fin m → A) := ∏ t, x (i t)
def Sheets.tensor (p : Sheets m A) (x : A → ℂ) (i : p.ι) := purePower m x (p.read i)
def Sheets.name (p : Sheets m A) (x : A → ℂ) := tab p.slots (p.tensor x)
def grouped (Γ : Menu) (m : ℕ) : Menu := Γ.map fun t => (sheets Γ m t.slots).name t.val

theorem grouped_mem {x : A → ℂ} (h : tab a x ∈ Γ) :
    (sheets Γ m a).name x ∈ grouped Γ m := List.mem_map.mpr ⟨_,h,rfl⟩

theorem site_grouped (a : Bundle A) (s : Site) (h : s ∈ used (sheets Γ m a).slots) :
    ∃ r ∈ used a, s = groupedSite Γ m r := by
  induction a with
  | empty => exact (Finset.notMem_empty _ h).elim
  | @atom I n b _ _ => exact ⟨⟨I,n⟩,Finset.mem_singleton_self _,Finset.mem_singleton.mp h⟩
  | pair a b ha hb =>
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨r,hr,he⟩ := ha h
      exact ⟨r,Finset.mem_union_left _ hr,he⟩
    · obtain ⟨r,hr,he⟩ := hb h
      exact ⟨r,Finset.mem_union_right _ hr,he⟩

theorem grouped_uses (s : Site) (h : (grouped Γ m).uses s.ι s.name) :
    ∃ r ∈ sites Γ, s = groupedSite Γ m r := by
  obtain ⟨t,ht,hu⟩ := h
  obtain ⟨t,hg,rfl⟩ := List.mem_map.mp ht
  obtain ⟨r,hr,he⟩ := site_grouped t.slots s (Γ := Γ) (m := m) ((mem_used _ _).mpr hu)
  exact ⟨r,used_subset t hg hr,he⟩

end Holant.Replica

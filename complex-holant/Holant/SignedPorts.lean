import Holant.InstanceFormula

/-!
# The finite list of physical types of a signed signature set

An atomic wire type remembers its domain and name. The two variances
use the same port. Repeated occurrences are removed before the program
and the library are prepared.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {X E : Type} [Fintype X] [Fintype E] {k : Subfield ℂ}
    {Γ Δ Ω : Menu} {ps qs rs : List Tower.Port} {d n : ℕ}

abbrev Replica.Site.port (s : Replica.Site) : Tower.Port := Tower.port (plus s)

def Bundle.wireTypes : {I : Type} → Bundle I → List Replica.Site
  | _, .empty => []
  | _, @Bundle.atom I name _ _ _ => [⟨I,name⟩]
  | _, .pair v w => v.wireTypes ++ w.wireTypes

theorem Bundle.mem_wireTypes {I : Type} (a : Bundle I) (s : Replica.Site) :
    s ∈ a.wireTypes ↔ a.uses s.ι s.name := by
  induction a with
  | empty => simp [wireTypes,uses]
  | atom I n b =>
    rcases s with ⟨A,m⟩
    simp [wireTypes,uses]
  | pair a b ha hb => simp [wireTypes,uses,ha,hb]

namespace Menu

def ports (Γ : Menu) :=
  ((Γ.flatMap fun t => t.slots.wireTypes).dedup).map Replica.Site.port

theorem mem_ports (s : Replica.Site) (h : Γ.uses s.ι s.name) : s.port ∈ ports Γ := by
  obtain ⟨t,m,u⟩ := h
  exact List.mem_map.mpr ⟨s,List.mem_dedup.mpr
    (List.mem_flatMap.mpr ⟨t,m,(t.slots.mem_wireTypes s).mpr u⟩),rfl⟩

theorem ready (Γ : Menu) : Ready k Γ (ports Γ) := by
  intro p h
  obtain ⟨s,u,rfl⟩ := List.mem_map.mp h
  obtain ⟨t,m,g⟩ := List.mem_flatMap.mp (List.mem_dedup.mp u)
  exact Draw.wire s.name true ⟨t,m,(t.slots.mem_wireTypes s).mp g⟩

def maxSize (Γ : Menu) := max 1 (((ports Γ).map Tower.Port.size).foldr max 0)

theorem maxSize_pos (Γ : Menu) : 0 < maxSize Γ :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem size (p : Tower.Port) (m : p ∈ ports Γ) : p.size ≤ maxSize Γ := by
  suffices ∀ ps : List Tower.Port, p ∈ ps → p.size ≤ (ps.map Tower.Port.size).foldr max 0 from
    (this _ m).trans (le_max_right _ _)
  intro ps
  induction ps with
  | nil => simp
  | cons q ps ih =>
    intro h
    rcases List.mem_cons.mp h with rfl|a
    · exact le_max_left _ _
    exact (ih a).trans (le_max_right _ _)

end Menu
end Holant

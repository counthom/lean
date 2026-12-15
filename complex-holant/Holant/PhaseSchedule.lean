import Holant.PhaseUniform

/-!
# Indexing the possible measured and residual types before the graph

The schedule lists the measured types with their common code.
Each retained type has the converters for every one of its sectors,
with the resulting wire in the next list.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {ps rs qs : List Port} {b : ℕ}

def Retained (k : Subfield ℂ) (Γ : Menu) (qs : List Port) (p : Port) : Prop :=
  ∃ (s : Layout.Sectors p.ι) (u : ∀ i, Bundle (s.V i)),
    Prepared k Γ p s u ∧ ∀ i, port (u i) ∈ qs

theorem Retained.mono (h : Retained k Γ qs p) (e : qs ⊆ rs) : Retained k Γ rs p := by
  obtain ⟨s,u,h,f⟩ := h
  exact ⟨s,u,h,fun i => e (f i)⟩

theorem Phase.list (h : Phase k Γ v ps rs qs b) :
    ∃ ms : List Port, ms.length = b ∧ ps.Perm (ms ++ rs) ∧
      (∀ p ∈ ms, 1 < p.size ∧ Measured k Γ p.wire v) ∧ (∀ p ∈ rs, Retained k Γ qs p) := by
  induction h with
  | nil => exact ⟨[],rfl,.nil,by simp,by simp⟩
  | @remove p ps rs qs b a m _ ih =>
    obtain ⟨ms,e,r,l,u⟩ := ih
    refine ⟨p :: ms,by simp [e],r.cons p,?_,u⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|g
    · exact ⟨a,m⟩
    exact l q g
  | @retain p s u ps rs qs b g _ ih =>
    obtain ⟨ms,e,r,l,f⟩ := ih
    refine ⟨ms,e,(r.cons p).trans List.perm_middle.symm,l,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact ⟨s,u,g,fun i => List.mem_append.mpr (Or.inl ((mem_children _ _).mpr ⟨i,rfl⟩))⟩
    exact (f q h).mono (List.subset_append_right _ _)

structure Schedule (k : Subfield ℂ) (Γ : Menu) (v : J → J ⊕ J → ℤ)
    (ps rs qs : List Port) (b : ℕ) where
  measured : List Port
  length : measured.length = b
  cover : ps.Perm (measured ++ rs)
  device : ∀ i : Fin measured.length, Device k Γ (measured.get i).wire v
  retained : ∀ p ∈ rs, Retained k Γ qs p
  large : ∀ p ∈ measured, 1 < p.size

theorem Phase.schedule (h : Phase k Γ v ps rs qs b) : Nonempty (Schedule k Γ v ps rs qs b) := by
  obtain ⟨ms,e,r,l,f⟩ := h.list
  exact ⟨⟨ms,e,r,fun i => (l _ (List.get_mem _ i)).2.device.some,f,fun _ h => (l _ h).1⟩⟩

namespace Schedule
variable (s : Schedule k Γ v ps rs qs b)

abbrev Types := Fin s.measured.length
abbrev Kind := Σ i : s.Types, (s.device i).B
abbrev source (i : s.Kind) := s.measured.get i.1
abbrev chosen (i : s.Kind) : Device k Γ (s.source i).wire v := s.device i.1
abbrev sector (i : s.Kind) : (s.chosen i).B := i.2

include s in
theorem sectors (p : Port) (hp : p ∈ rs) :
    ∃ (z : Layout.Sectors p.ι) (u : ∀ i, Bundle (z.V i)),
      ResidualData k Γ p.wire z ∧ ∀ i, port (u i) ∈ qs ∧
        HasMap k Γ p.wire (u i) (z.c.E i) ∧ HasMap k Γ (u i) p.wire (z.c.R i) := by
  obtain ⟨z,u,h,f⟩ := s.retained p hp
  exact ⟨z,u,h.residual,fun i => ⟨f i,h.put i,h.read i⟩⟩

end Schedule
end Holant.Tower

import Holant.TraceTransport

/-!
# Recover a vector from the projections of its rows

The compatible projections avoid selecting a spanning tree of the overlap
graph or inverting a rectangular matrix over a semisimple algebra.
-/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Action C V}

namespace Focus
variable {F : Focus ρ} {g : F.group} {U T : Submodule ℂ V} {L : Submodule ℂ F.space}

def recover (q : Minimal F.group L) (U T : Submodule ℂ V) : Submodule ℂ V where
  carrier := {x | ∃ y ∈ T, ∀ s ∈ C.S, F.row s y = q.proj (U.map (F.row s)) (F.row s x)}
  zero_mem' := ⟨0,T.zero_mem,fun _ _ => by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro x v ⟨y,a,h⟩ ⟨w,b,l⟩
    exact ⟨_,T.add_mem a b,fun s m => by rw [map_add,map_add,map_add,h _ m,l _ m]⟩
  smul_mem' := by
    rintro c x ⟨y,a,h⟩
    exact ⟨_,T.smul_mem c a,fun s m => by rw [map_smul,map_smul,map_smul,h _ m]⟩

theorem col_recover (q : Minimal F.group L) (h : ρ.irreducible) (p : Push ρ U T)
    (b : t ∈ C.S) (w : F.space) : F.col t w ∈ recover q U T := by
  by_cases z : F.col t = 0
  · rw [z]; exact (recover q U T).zero_mem
  obtain ⟨s,g,l⟩ := F.find_row h b z
  let P := U.comap (F.col t)
  have f : F.col t (q.proj P w) ∈ T := l.into p (q.proj_mem P w)
  refine ⟨_,f,?_⟩
  intro r a
  rcases F.overlap a b with x|⟨k,d⟩
  · rw [x,x,map_zero]
  rw [d.overlap,d.overlap,d.identify p]
  exact (q.proj_move k P w).symm

theorem Push.eq [FiniteDimensional ℂ V] (F : Focus ρ) (h : ρ.irreducible)
    (p : Push ρ U T) : U = T := by
  let := F.nontrivial
  obtain ⟨L,q⟩ := minimal_exists F.group
  have all : recover q U T = ⊤ := F.span_columns h (fun _ b => col_recover q h p b)
  refine le_antisymm ?_ p.le
  intro x u
  have m : x ∈ recover q U T := by rw [all]; trivial
  obtain ⟨y,v,f⟩ := m
  have e : y = x := by
    apply F.separate h
    intro s a
    by_cases z : F.row s = 0
    · rw [z]; rfl
    obtain ⟨t,g,l⟩ := F.find_column h a z
    exact (f s a).trans (q.proj_fix (F.simple h) (l.finite p) ⟨x,u,rfl⟩)
  exact e ▸ v

end Focus
end Holant.Visibility

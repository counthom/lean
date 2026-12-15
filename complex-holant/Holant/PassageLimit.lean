import Holant.OrbitAlgebra

/-!
# An entire passage retains a single orbit limit of its original menu

Choose an occurrence, not merely a value, of each old name. Project
a later tuple to those occurrences. The first orbit closure is stable
under changes of basis and is closed, so it contains this projection
of every later limit. No inverse to a limiting basis is assumed.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {v : Values Γ} {w : Values Δ}

theorem orbit_initial (Γ : Menu) : inOrbitClosure Γ (initial Γ) := by
  apply mem_zClosure
  refine ⟨Change.compact 1,?_⟩
  funext i
  simp only [initial,Change.apply,Change.compact_matrix,rho_one,one_mulVec]

def moveValues (g : Change) (v : Values Γ) : Values Γ :=
  fun i => g.run (Γ.get i).slots (v i)

theorem orbit_move (hv : inOrbitClosure Γ v) (g : Change) :
    inOrbitClosure Γ (moveValues g v) := by
  apply zClosure_map (c := coords Γ) (d := coords Γ) (F := moveValues g) _ hv
  · rintro _ ⟨f,rfl⟩
    apply mem_zClosure
    refine ⟨g.comp f,?_⟩
    funext i
    change (g.comp f).apply (Γ.get i) = g.run _ (f.apply _)
    rw [Change.apply,Change.matrix_comp,← mulVec_mulVec]
    rfl
  rintro ⟨i,j⟩
  let : Fintype (Γ.get i).ι := @Fintype.ofFinite _ (Γ.get i).slots.finite
  change PolyFn (coords Γ) (fun u => g.run (Γ.get i).slots (u i) j)
  simp_rw [Change.run_eq,mulVec,dotProduct]
  exact PolyFn.sum fun t => (PolyFn.const _ _).mul (PolyFn.var (coords Γ) ⟨i,t⟩)

theorem follow_name (t : Table) (h : t ∈ Δ) :
    ∃ F : Values Δ → t.ι → ℂ, (∀ w, tab t.slots (F w) ∈ changed Δ w) ∧
      (∀ j, PolyFn (coords Δ) (fun w => F w j)) ∧ ∀ g, F (moved Δ g) = g.apply t := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
  exact ⟨fun w => w i,fun w => List.mem_ofFn.mpr ⟨i,rfl⟩,
    fun j => PolyFn.var (coords Δ) ⟨i,j⟩,fun _ => rfl⟩

theorem limit_projection (hv : inOrbitClosure Γ v) (s : changed Γ v ⊆ Δ)
    (hw : inOrbitClosure Δ w) :
    ∃ u : Values Γ, inOrbitClosure Γ u ∧ changed Γ u ⊆ changed Δ w := by
  choose F hf hp he using fun i : Fin Γ.length =>
    follow_name (tab (Γ.get i).slots (v i)) (s (List.mem_ofFn.mpr ⟨i,rfl⟩))
  let p : Values Δ → Values Γ := fun w i => F i w
  refine ⟨p w,zClosure_map (c := coords Δ) (d := coords Γ) (F := p) ?_ hw ?_,?_⟩
  · exact fun i => hp i.1 i.2
  · rintro _ ⟨g,rfl⟩
    have e : p (moved Δ g) = moveValues g v := funext fun i => he i g
    exact e.symm ▸ orbit_move hv g
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact hf i w

theorem Passage.limit (e : Passage k Γ Δ) :
    ∃ v, inOrbitClosure Γ v ∧ changed Γ v ⊆ Δ := by
  induction e with
  | enlarge h => exact ⟨_,orbit_initial _,by rw [changed_initial]; exact h.keep⟩
  | reduce _ v hv _ _ => exact ⟨v,hv,List.Subset.refl _⟩
  | trans _ _ l r =>
    obtain ⟨v,hv,u⟩ := l
    obtain ⟨w,hw,t⟩ := r
    obtain ⟨x,hx,p⟩ := limit_projection hv u hw
    exact ⟨x,hx,List.Subset.trans p t⟩

end Holant.Replica

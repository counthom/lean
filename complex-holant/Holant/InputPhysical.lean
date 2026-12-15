import Holant.InputCatalogue

/-! # Forgetting the individual tags at an input graph -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}

variable {A : Type} [Fintype A] {a : Bundle A} {z : A → ℂ}

theorem trivial_change (a : Bundle A) (z : A → ℂ) : (Change.compact 1).run a z = z := by
  rw [Change.run_eq,Change.compact_matrix,rho_one,one_mulVec]

def Available (k : Subfield ℂ) (Γ : Menu) (x : State W G) :=
  ∀ i, ∃ p : Packing (incidence W G i), InCone k Γ p.slots (tensor x i ∘ p.place.symm)

theorem Available.in_pack (h : Available k Γ x) (i : X) (p : Packing (incidence W G i)) :
    InCone k Γ p.slots (tensor x i ∘ p.place.symm) := by
  obtain ⟨q,hq⟩ := h i
  exact (hq.perm (q.change p)).same (by intro a; simp)

theorem tag_lower (W : E → Tower.Port) :
    ∃ p : TagMap, ∀ e, p.lower (tag W e) = (W e).wire := by
  obtain ⟨p,h⟩ := assign_bundles (W := localType (edges W)) (fun z => (W z.1).wire)
  exact ⟨p,fun e => h ⟨e,()⟩⟩

theorem Available.models (h : Available k Γ x) (l : ∀ e, Live Γ (W e).wire)
    {p : TagMap} (hp : ∀ e, p.lower (tag W e) = (W e).wire) :
    Models k Γ p (catalogue x) (Change.compact 1) := by
  apply Models.of_names
  intro t ht
  obtain ⟨⟨i,u⟩,rfl⟩ := mem_listed.mp ht
  have e : incidence W G i = (fun j => p.lower (site W G i j)) := by
    funext j
    rw [site,lower_side,hp]
  change Live Γ (p.lower (panelAt W G i).slots) ∧ InCone k Γ (p.lower (panelAt W G i).slots)
    ((Change.compact 1).run (panelAt W G i).slots (x ⟨i,()⟩))
  constructor
  · apply ((panelAt W G i).lower p).live
    intro j
    change Live Γ (p.lower (site W G i j))
    rw [← congrFun e j,incidence]
    cases (G i).sign j
    · exact (l _).dual
    exact l _
  have g := h.in_pack i
  rw [e] at g
  erw [trivial_change]
  apply (g ((panelAt W G i).lower p)).same
  intro a
  exact congrArg (x ⟨i,()⟩) ((panelAt W G i).place.apply_symm_apply a)

theorem Available.erase (h : Available k Γ x) (l : ∀ e, Live Γ (W e).wire) (e : E)
    {P : Sq (W e).ι} (hp : ConeMap ⊤ (catalogue x) (tag W e) (tag W e) P) :
    ConeMap k Γ (W e).wire (W e).wire P := by
  obtain ⟨p,r⟩ := tag_lower W
  have g := (h.models l r).cone hp
  rw [TagMap.pair,TagMap.dual,r,trivial_change] at g
  exact g

end Holant.Layout.Compression

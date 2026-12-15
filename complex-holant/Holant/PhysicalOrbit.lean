import Holant.SlicePassage

/-!
# Relating the common physical change to individual edge tags

Every physical change induces a simultaneous change of all the
separate edge tags. Both orientations are imposed at once.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}

theorem run_packing {I : Type} [Fintype I] [DecidableEq I] {U : I → Type}
    [∀ i, Fintype (U i)] {u : ∀ i, Bundle (U i)} (p : Packing u) (g : Change)
    (b : (∀ i, U i) → ℂ) :
    g.run p.slots (b ∘ p.place.symm) ∘ p.place =
      across (fun j => g.matrix (u j)) *ᵥ b := by
  rw [Change.run_eq,← p.matrix g,submatrix_mulVec_equiv]

theorem tag_change (W : E → Tower.Port) (g : Change) :
    ∃ f : Change, ∀ e s, f.matrix ((tag W e).side s) = g.matrix ((W e).wire.side s) := by
  obtain ⟨f,t,r⟩ := realize (V := W) (U := fun e => g.matrix (W e).wire)
    (T := fun e => (g.matrix (W e).wire.dual)ᵀ) (fun e => g.cancel _)
  refine ⟨f,fun e s => ?_⟩
  cases s
  · rw [Bundle.side_f,Bundle.side_f,r,transpose_transpose]
  exact t _

theorem packed_change (x : State W G) (p : ∀ i, Packing (incidence W G i)) (g : Change) :
    ∃ f, actOn (wires W G) x f =
      pack W G (fun i => g.run (p i).slots (tensor x i ∘ (p i).place.symm) ∘ (p i).place) := by
  obtain ⟨f,r⟩ := tag_change W g
  refine ⟨f,state_ext fun i => ?_⟩
  rw [site_move,tensor_pack,run_packing]
  have e : (fun j => f.matrix (site W G i j)) = fun j => g.matrix (incidence W G i j) :=
    funext fun _ => r _ _
  rw [e]

variable {v : Values Γ}

theorem physical_limit (p : ∀ i, Packing (incidence W G i)) (hv : inOrbitClosure Γ v)
    (h : ∀ i, CarriesTensor Γ v (p i).slots
      (tensor x i ∘ (p i).place.symm) (tensor y i ∘ (p i).place.symm)) :
    Limit x y := by
  choose D hp he r using h
  let Z (w : Values Γ) := pack W G (fun i => D i w ∘ (p i).place)
  have e : Z v = y := by
    apply state_ext
    intro i
    unfold Z
    rw [tensor_pack,he,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  rw [← e]
  refine zClosure_map (c := coords Γ) (d := cells) (F := Z) ?_ hv ?_
  · rintro ⟨⟨i,t⟩,a⟩
    exact hp i ((p i).place ((panelAt W G i).place.symm a))
  rintro _ ⟨g,rfl⟩
  apply mem_zClosure
  change Z (moved Γ g) ∈ _
  unfold Z
  simp only [r]
  exact packed_change x p g

end Holant.Layout.Compression

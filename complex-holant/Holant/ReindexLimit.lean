import Holant.RecordLayer
import Holant.GraphReindex

/-! # Transport of independent tagged changes under edge renumbering -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network
variable {E F X : Type} [Fintype E] [Fintype F] [Fintype X] {W : E → Tower.Port}
    {U : F → Tower.Port} {G : X → Ports E} (e : E ≃ F)

def back (y : State U (reindex e G)) : State (U ∘ e) G :=
  pack _ _ (fun i z => tensor y i z)

theorem back_action (x : State U (reindex e G)) (g : Change) :
    ∃ f, actOn (wires (U ∘ e) G) (back e x) f =
      back e (actOn (wires U (reindex e G)) x g) := by
  obtain ⟨f,h⟩ := Faces.prescribe (edges (U ∘ e))
    (fun i _ b => g.matrix ((tag U (e i)).side b)) (fun _ _ => g.cancel _)
  refine ⟨f,state_ext fun i => ?_⟩
  rw [site_move,back,tensor_pack,back,tensor_pack,site_move]
  exact congrArg (fun M => across M *ᵥ tensor x i)
    (funext fun j => h ((G i).edge j) () ((G i).sign j))

theorem back_limit {x y : State U (reindex e G)} (h : Limit x y) :
    Limit (back e x) (back e y) := by
  refine zClosure_map (d := cells) (F := back e) ?_ h ?_
  · rintro ⟨⟨i,t⟩,a⟩
    exact PolyFn.var (cells (U := Vertex.Space (vertices (edges U) (nodes U (reindex e G)))))
      ⟨⟨i,()⟩,(panelAt U (reindex e G) i).place ((panelAt (U ∘ e) G i).place.symm a)⟩
  rintro _ ⟨g,rfl⟩
  exact mem_zClosure (back_action e x g)

theorem back_rename (x : State (U ∘ e) G) :
    back e (renameState (U := U) (G := G) e rfl x) = x := by
  rw [back,renameState,tensor_pack]
  exact pack_tensor x

end Holant.Layout.Compression

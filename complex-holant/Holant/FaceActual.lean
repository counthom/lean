import Holant.FaceOppositeSlice
import Holant.BatchPairing
import Holant.SheetEntry

/-!
# The open entries for the two physical graph constructions

All residual ends stay separate, including the opposite ends of a
loop. Summing matched values at those ends is unnecessary here.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement.Closing
variable {M U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X]
    {p : Port} {q : U → Port} {G : X → Ports (M ⊕ U)}
    {K : Type} [Fintype K] [DecidableEq K] {x : State (Fusion.wires M p q) G}

open Compression.Sheets

omit [DecidableEq M] [DecidableEq U] in
theorem copied_actual (g : Grouping K p) {y : State (g.types M q) (portList K G)}
    (h : g.Copied x y) :
    copiedEntry (P := fun _ => p) (H := fun _ => g.port) (fun _ => g.expand) x y := by
  intro u v w
  have e (j : K) :
      g.sheet (q := q) (patch (P := fun _ => g.port) u v (distribute K q w)) j =
        patch (P := fun _ => p) (fun i => g.expand (u i) j)
          (fun i => g.expand (v i) j) (w j) := by
    funext a
    obtain ⟨i,b⟩ := a
    cases i <;> cases b <;> rfl
  simp only [slice,of_apply,raw,h _ _,e]
  exact Finset.prod_comm

open Fusion
variable {Y : Type} [Fintype Y] [DecidableEq Y] {c : Compression.Closed G}
    {a : X → Y} {σ : Equiv.Perm M} {y : State (enlarged M p q) (collectPorts G a)}

omit [DecidableEq M] [DecidableEq U] in
theorem batch_raw (h : Batched c a σ x y) (t : Tests M p q) :
    raw y (test t) = raw x (forget (test t)) * ∏ i, link test σ i t := by
  simp only [raw,h _ _,response,Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·)
    (prod_fibers a (fun i => tensor x i (restrictEnds G (forget (test t)) i)))
    (prod_fibers (fun i => loc c a i false) (fun i => link test σ i t))

omit [DecidableEq M] [DecidableEq U] in
theorem batch_actual (h : Batched c a σ x y) :
    pairedEntry (P := fun _ => p) (dummy (coords M p) σ (fun _ => rfl)) x y := by
  intro w
  ext u v
  let t : Tests M p q := (Fusion.merge (paired p) q u (fun i => w (i,true)),
    Fusion.merge (paired p) q v (fun i => w (i,false)))
  have f : test t = patch (P := fun _ => paired p) u v w := by
    funext ⟨i,b⟩
    cases i <;> cases b <;> rfl
  have e : forget (test t) = patch (P := fun _ => p)
      (fun i => (u i).1) (fun i => (v i).1) w := by
    funext ⟨i,b⟩
    cases i <;> cases b <;> rfl
  rw [slice,of_apply,← f,batch_raw h,e]
  apply congrArg (raw x _ * ·)
  apply Finset.prod_congr rfl
  intro i _
  rw [straight_eq]
  rfl

end Holant.Layout.Network.Faces

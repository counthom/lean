import Holant.GraphOutputs

/-!
# Entries on an open graph boundary

Since the address map is bijective, fixing both vectors on the open
boundary fixes every incidence variable. The open tensor entry is
then simply a product, including for self-loops.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}
open Measurement.Closing Measurement.Device
variable {T Y : Type}

abbrev Ends (W : E → Tower.Port) := ∀ z : E × Bool, (W z.1).ι

def assign (u v : Boundary (physical W)) : Ends W :=
  fun z => if z.2 then u z.1 else v z.1

def restrictEnds (G : X → Ports E) (w : Ends W) : Config W G :=
  fun i j => w (atEdge G ⟨i,j⟩)

omit [Fintype X] [Fintype E] in
theorem restrict_coords (c : Closed G) (t : Config W G) :
    restrictEnds G (coordsAt c t) = t := by
  funext i j
  exact read_at c (T := fun e => (W e).ι) (fun p => t p.1 p.2) ⟨i,j⟩

omit [Fintype X] [Fintype E] in
theorem coords_restrict (c : Closed G) (w : Ends W) :
    coordsAt c (restrictEnds G w) = w := by
  funext z
  obtain ⟨p,rfl⟩ := c.surjective z
  exact read_at c (T := fun e => (W e).ι) (fun q => w (atEdge G q)) p

omit [Fintype X] [Fintype E] in
theorem ends_iff (c : Closed G) (t : Config W G) (u v : Boundary (physical W)) :
    (endsAt c t true = u ∧ endsAt c t false = v) ↔ t = restrictEnds G (assign u v) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    have e : assign (endsAt c t true) (endsAt c t false) = coordsAt c t := by
      funext ⟨e,b⟩
      cases b <;> rfl
    rw [e,restrict_coords]
  rintro rfl
  exact ⟨funext (fun e => congrFun (coords_restrict c (assign u v)) (e,true)),
    funext (fun e => congrFun (coords_restrict c (assign u v)) (e,false))⟩

theorem cut_entry [DecidableEq E] (c : Closed G) (x : State W G) (u v : Boundary (physical W)) :
    cutTensor c x u v = ∏ i, tensor x i (restrictEnds G (assign u v) i) := by
  simp only [cutTensor,Matrix.sum_apply,Matrix.single_apply,ends_iff]
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]

end Holant.Layout.Compression

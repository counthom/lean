import Holant.SheetGroup

/-! # Exact realization of the copied graph, including the remaining wires -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression.Sheets
open Classical Replica Residual Network Tower Measurement Measurement.Closing Measurement.Device

variable {M U X T Y : Type} [Fintype M] [Fintype U] [Fintype X]
    {p : Port} {q : U → Port} {G : X → Ports (M ⊕ U)}
    {k : Subfield ℂ} {Γ : Menu} {ps : List Port}
open Fusion
variable {K : Type} [Fintype K] [DecidableEq K]
namespace Grouping
variable (g : Grouping K p) {x : State (Fusion.wires M p q) G}

def Copied (x : State (Fusion.wires M p q) G) (z : State (g.types M q) (portList K G)) : Prop :=
  ∀ i w, tensor z i (restrictEnds (portList K G) w i) =
    ∏ j, tensor x i (restrictEnds G (g.sheet w j) i)

theorem copy_graph (h : Available k Γ x) :
    ∃ z, Available k Γ z ∧ g.Copied x z := by
  let f (i : X) (w : Ends (g.types M q)) :=
    ∏ j, tensor x i (restrictEnds G (g.sheet w j) i)
  have a (i : X) : Realized k Γ (siteMarks (portList K G) (id : Ends (g.types M q) → _) i)
      (f i) := by
    rw [g.marks_vertex]
    exact Realized.product _ _ (fun j => h.respond (fun w => g.sheet w j) i)
  exact synthesize id f a

def spread (K : Type) (q : U → Port) :
    (K → Boundary (physical q)) ≃ Boundary (physical (separate K q)) where
  toFun w i := w i.1 i.2
  invFun v k i := v (k,i)
  left_inv _ := rfl
  right_inv _ := rfl

def unravel (u : M → g.port.ι) (i : K) (e : M) := g.expand (u e) i

variable [DecidableEq M] [DecidableEq U] {z : State (g.types M q) (portList K G)}

omit [Fintype M] [Fintype U] [DecidableEq M] [DecidableEq U] [DecidableEq K] in
theorem sheet_coords (u v : M → g.port.ι) (w : K → Boundary (physical q)) (i : K) :
    g.sheet (q := q) (assign (W := g.types M q)
      (merge g.port (separate K q) u (spread K q w))
      (merge g.port (separate K q) v (spread K q w))) i =
    assign (W := Fusion.wires M p q)
      (merge p q (g.unravel u i) (w i)) (merge p q (g.unravel v i) (w i)) := by
  funext ⟨e,b⟩
  cases e <;> cases b <;> rfl

theorem copied_entry (h : g.Copied x z) (c : Closed G)
    (u v : M → g.port.ι) (w : K → Boundary (physical q)) :
    cutTensor (closed K c) z (merge g.port (separate K q) u (spread K q w))
      (merge g.port (separate K q) v (spread K q w)) =
    ∏ i, cutTensor c x (merge p q (g.unravel u i) (w i)) (merge p q (g.unravel v i) (w i)) := by
  simp only [cut_entry,h _ _,g.sheet_coords]
  exact Finset.prod_comm

theorem cut_copies (h : g.Copied x z) (c : Closed G) :
    Fusion.cut (closed K c) z =
      Closing.sheets (V := coords M p) (A := coords M g.port) (fun _ => g.expand) (Fusion.cut c x) := by
  apply Matrix.ext
  intro u v
  let f (i : K) (w : Boundary (physical q)) :=
    cutTensor c x (merge p q (g.unravel u i) w) (merge p q (g.unravel v i) w)
  change (∑ w, cutTensor (closed K c) z
    (merge g.port (separate K q) u w) (merge g.port (separate K q) v w)) = ∏ i, ∑ w, f i w
  rw [← (spread K q).sum_comp,Fintype.prod_sum f]
  exact Finset.sum_congr rfl fun w _ => g.copied_entry h c u v w

end Grouping
end Holant.Layout.Compression.Sheets

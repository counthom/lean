import Holant.InputAvailable

/-!
# Simultaneous compression of a closed input graph over the complex numbers

The list of smaller wires is fixed before the graph. Every occurrence
uses the same enlarged menu. Only the encodings and the assignment of
a wire from that list to each edge may depend on the graph.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}

variable {ps : List Tower.Port}

structure Compressed (k : Subfield ℂ) (Δ : Menu) (ps : List Tower.Port)
    (x : State W G) (V : E → Tower.Port) (J : Rect W V) (L : Rect V W) : Prop where
  types : ∀ e, V e ∈ ps
  left : ∀ e, L e * J e = 1
  put : ∀ e, ConeMap k Δ (W e).wire (V e).wire (J e)
  read : ∀ e, ConeMap k Δ (V e).wire (W e).wire (L e)
  available : Available k Δ (push (both J L) x)
  full : FullCuts (push (both J L) x)
  value : closedValue (push (both J L) x) = closedValue x

def ZeroMinimum (x : State W G) :=
  ∃ y, Limit x y ∧ Balanced y ∧ ∃ i, tensor y i = 0

theorem ZeroMinimum.value (h : ZeroMinimum x) (c : Closed G) : closedValue x = 0 := by
  obtain ⟨y,r,_,i,hi⟩ := h
  rw [← r.value c]
  by_contra g
  exact nonzero_at g i hi

def Initialized (k : Subfield ℂ) (Δ : Menu) (ps : List Tower.Port) (x : State W G) :=
  ZeroMinimum x ∨ ∃ V J L, Compressed k Δ ps x V J L

/-- The approved target list may depend on the input port at the edge.
All choices use the same menu and are applied in a single step. -/
theorem compress_into (c : Closed G) (h : Available k Γ x) (l : ∀ e, Live Γ (W e).wire)
    (t : Extends k Γ Δ) {qs : E → List Tower.Port} (sub : ∀ e, qs e ⊆ ps)
    (b : ∀ e, Tower.Atlas k Γ Δ (W e) (qs e)) :
    ZeroMinimum x ∨ ∃ V J L, Compressed k Δ ps x V J L ∧ ∀ e, V e ∈ qs e := by
  obtain ⟨y,m,u⟩ := minimum x
  by_cases nz : ∀ i, tensor y i ≠ 0
  · obtain ⟨v,f⟩ := m.replay
    choose V hv r using fun e => reduce_edge c u nz f h l e (b e)
    let d (e : E) := (r e).some
    let J : Rect W V := fun e => (d e).code.J
    let L : Rect V W := fun e => (d e).code.L
    let F : Rect W V := fun e => (d e).F
    have s : Supports c y F := ⟨u,fun e => (d e).aligned.frame,fun e => (d e).fixes,
      fun e => (d e).unit⟩
    have g : Limit (push (both J L) x) (project F y) := by
      refine push_limit f s (Q := fun e => (d e).Q) (fun e => (d e).aligned) (fun e => ?_)
      exact (d e).code.image.symm ▸ (d e).carried
    have j : ∀ e, ConeMap k Δ (W e).wire (V e).wire (J e) := fun e => (d e).code.put
    have a : ∀ e, ConeMap k Δ (V e).wire (W e).wire (L e) := fun e => (d e).code.read
    exact .inr ⟨V,J,L,⟨fun e => sub _ (hv e),fun e => (d e).code.left,j,a,(h.keep t).encode j a,s.source g,
      (g.value c).symm.trans (s.value.trans (m.value c))⟩,hv⟩
  push Not at nz
  exact .inl ⟨y,m,u,nz⟩

theorem compress_graph (c : Closed G) (h : Available k Γ x) (l : ∀ e, Live Γ (W e).wire)
    (t : Extends k Γ Δ) (b : ∀ e, Tower.Atlas k Γ Δ (W e) ps) :
    Initialized k Δ ps x := by
  rcases compress_into c h l t (fun _ => List.Subset.refl ps) b with z|⟨V,J,L,r,_⟩
  · exact Or.inl z
  exact Or.inr ⟨V,J,L,r⟩

theorem Initialized.full_value (h : Initialized k Δ ps x) (c : Closed G) :
    closedValue x = 0 ∨ ∃ V : E → Tower.Port, (∀ e, V e ∈ ps) ∧
      ∃ z : State V G, Available k Δ z ∧ FullCuts z ∧ closedValue z = closedValue x := by
  rcases h with z|⟨V,J,L,d⟩
  · exact .inl (z.value c)
  exact .inr ⟨V,d.types,_,d.available,d.full,d.value⟩

end Holant.Layout.Compression

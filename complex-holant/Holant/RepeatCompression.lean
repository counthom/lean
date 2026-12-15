import Holant.ProgramPrefix
import Holant.ClosedPorts

/-! # Repeating compression after arbitrary later passages -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]

namespace Diagram
variable {D : Diagram X}

/-- Supplying a diagram over the type list does not require full cuts. -/
def SupportedOn (k : Subfield ℂ) (Γ : Menu) (ps : List Port) (D : Diagram X) :=
  Compression.Available k Γ D.state ∧ ∀ e, D.W e ∈ ps

abbrev converted (D : Diagram X) (V : D.E → Port) (J : Rect D.W V) (L : Rect V D.W) :
    Diagram X := ⟨D.E,V,D.G,D.closed,push (Compression.both J L) D.state⟩

def CompressionStep (k : Subfield ℂ) (Γ : Menu) (ps : List Port) (D T : Diagram X) :=
  ∃ (V : D.E → Port) (J : Rect D.W V) (L : Rect V D.W),
    Compressed k Γ ps D.state V J L ∧ T = D.converted V J L ∧
    ∀ e, V e = D.W e ∨ (V e).size < (D.W e).size

theorem SupportedOn.compress (h : SupportedOn k Δ ps D) (a : ClosedPorts k Γ ps)
    (e : Passage k Γ Δ) :
    (ZeroMinimum D.state ∧ D.scalar = 0) ∨ ∃ T : Diagram X,
      CompressionStep k Δ ps D T ∧ Input k Δ ps [] T ∧
      T.scalar = D.scalar ∧ Fintype.card T.E = Fintype.card D.E ∧ T.arity = D.arity := by
  have l (i : D.E) : Live Δ (D.W i).wire := (live_draw (e.identity (a.ready _ (h.2 i)))).left
  rcases compress_into D.closed h.1 l (.start e.reach.over) (fun i => permitted_subset (h.2 i))
      (fun i => a.atlas e (h.2 i)) with z|⟨V,J,L,g,v⟩
  · exact Or.inl ⟨z,z.value D.closed⟩
  refine Or.inr ⟨D.converted V J L,⟨V,J,L,g,rfl,?_⟩,
    Input.initial g.available g.types g.full,g.value,rfl,rfl⟩
  intro i
  exact (mem_permitted.mp (v i)).imp_right And.right

theorem SupportedOn.passage (h : SupportedOn k Γ ps D) (e : Passage k Γ Δ) :
    ∃ y : State D.W D.G, Compression.Limit D.state y ∧
      SupportedOn k Δ ps (D.move y) ∧ closedValue y = D.scalar := by
  obtain ⟨y,d,t,v,_⟩ := h.1.passage e D.closed
  exact ⟨y,t,⟨d,h.2⟩,v⟩

end Diagram
end Holant.Tower

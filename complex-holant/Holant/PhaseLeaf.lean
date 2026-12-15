import Holant.PhaseRegistry

/-!
# Applying the walk formula at a terminal list

Only the vertex families and the closed wiring are supplied by the
graph. The residual tests, including those on carried line types,
are part of the fixed system.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
open Layout.Network
open scoped Kronecker

variable {ps : List Port} {ls : List LineType}

structure Terminal (k : Subfield ℂ) (Γ : Menu) (ps : List Port) (ls : List LineType) where
  over : Γ.over k
  free : NoQ k Γ
  lines : AvailableLines k Γ ls
  sect : ∀ i : Fin ps.length, Layout.Sectors (ps.get i).ι
  tests : ∀ i, ResidualData k Γ (ps.get i).wire (sect i)

theorem ResidualList.terminal (h : ResidualList k Γ ps) (hg : Γ.over k) (hq : NoQ k Γ)
    (e : AvailableLines k Γ ls) : Nonempty (Terminal k Γ ps ls) := by
  choose s hs using fun i : Fin ps.length => h (ps.get i) (List.get_mem _ i)
  exact ⟨⟨hg,hq,e,s,hs⟩⟩

namespace Terminal
variable (d : Terminal k Γ ps ls)

abbrev IndexOf (ps : List Port) (ls : List LineType) := Fin ps.length ⊕ Fin ls.length

def thin (j : Fin ls.length) : Layout.Sectors (ls.get j).port.ι := by
  have r := (d.lines _ (List.get_mem ls j)).resolution
  have h := line_cuts r
  exact ⟨(ls.get j).I,fun _ => Fin 1,(ls.get j).proj,h.choose,h.choose_spec,r.complete⟩

def edge : IndexOf ps ls → Edge
  | .inl i => ⟨ps.get i,d.sect i⟩
  | .inr j => ⟨(ls.get j).port,d.thin j⟩

theorem residual (i : IndexOf ps ls) : ResidualData k Γ (d.edge i).port.wire (d.edge i).sectors := by
  cases i with
  | inl i => exact d.tests i
  | inr j =>
    have r := d.lines _ (List.get_mem ls j)
    refine ⟨r.label,?_⟩
    intro Δ e
    change AllReversed k Δ (ls.get j).port.wire (ls.get j).proj ∧
      AllReversed k Δ ((ls.get j).port.wire ⊙ₕ (ls.get j).port.wire) (double (ls.get j).proj)
    refine ⟨line_tests r.resolution.trace_one,line_tests (fun i => ?_)⟩
    rw [double,trace_kronecker,r.resolution.trace_one,one_mul]

/-- The extra line types carried by the program require no returns,
including when many line labels never occur in the network. -/
theorem evaluate [IsAlgClosed k] [ConjField k] {E X : Type} [Fintype E] [Fintype X]
    (t : E → IndexOf ps ls) (N : X → Node (d.edge ∘ t)) (x : Data (d.edge ∘ t) N)
    (alph : ∀ i, Alphabet k Γ (N i).label.wire)
    (draw : ∀ i, Layout.Joint k Γ (N i).label.wire (Layout.Network.physical (d.edge ∘ t) N i)
      (original (d.edge ∘ t) N x i))
    (c : Closed (d.edge ∘ t) N)
    (f : ∀ i j, (∃ h, t ((N i).edge j) = .inl h) → ∀ s, Returns x i j s) :
    ∃ (y : Data (d.edge ∘ t) N) (m : Minimum k ⊤ Γ (d.edge ∘ t) N x y), Evaluation m c := by
  have g : Layout.Network.Family k Γ (d.edge ∘ t) N x := ⟨fun e => d.residual (t e),alph,draw,c.injective⟩
  apply g.ordinary d.over d.free _ c
  intro i j
  cases h : t ((N i).edge j) with
  | inl z => exact Or.inl (f i j ⟨z,h⟩)
  | inr z =>
    right
    change ∀ s, Fintype.card ((d.edge (t ((N i).edge j))).sectors.V s) = 1
    rw [h]
    exact fun _ => Fintype.card_fin 1

end Terminal
end Holant.Tower

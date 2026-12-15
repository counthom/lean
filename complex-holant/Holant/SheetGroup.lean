import Holant.SheetSlots

/-! # The grouped packet has exactly the signed marks of the copies -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression.Sheets
open Classical Replica Residual Network Tower Measurement Measurement.Closing Measurement.Device

variable {M U X T Y : Type} [Fintype M] [Fintype U] [Fintype X]
    {p : Port} {q : U → Port} {G : X → Ports (M ⊕ U)}
    {k : Subfield ℂ} {Γ : Menu} {ps : List Port}
open Fusion
variable {K : Type} [Fintype K] [DecidableEq K]
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    (d : Device k Γ p.wire v)

structure Grouping (K : Type) [Fintype K] (p : Port) where
  port : Port
  expand : port.ι ≃ (K → p.ι)
  law : ∀ {T : Type} (b : Bool) (f : T → port.ι),
    marks (port.wire.side b) f =
      ∑ i, marks (p.wire.side b) (fun t => expand (f t) i)

def togetherPort (h : 1 < p.size) : Grouping (J ⊕ J) p where
  port := Tower.port (d.u ⊙ₕ d.u)
  expand := doubles d.e
  law := by
    intro T b f
    have r : 1 < Nat.card p.ι := by rw [Nat.card_eq_fintype_card]; exact h
    change marks ((d.u ⊙ₕ d.u).side b) f = _
    rw [Bundle.side_pair,marks,Fintype.sum_sum_type]
    exact congrArg₂ (· + ·)
      (site_marks (sites_side d.sites b) r (fun t => (f t).1))
      (site_marks (sites_side d.sites b) r (fun t => (f t).2))

abbrev separate (K : Type) (q : U → Port) (i : K × U) := q i.2

namespace Grouping
variable (g : Grouping K p)

abbrev types (M : Type) (q : U → Port) := Fusion.wires M g.port (separate K q)

def sheet (z : Ends (g.types M q)) (k : K) : Ends (Fusion.wires M p q)
  | (.inl i,b) => g.expand (z (.inl i,b)) k
  | (.inr j,b) => z (.inr (k,j),b)

variable (w : T → Ends (g.types M q))

omit [Fintype M] [Fintype U] [DecidableEq K] in
theorem marks_at (e : M ⊕ U) (b : Bool) :
    (∑ i : CopiesAt K e, edgeMarks w (edge e i,b)) =
      ∑ j : K, edgeMarks (fun t => g.sheet (w t) j) (e,b) := by
  cases e with
  | inl i =>
    change (∑ _ : Unit, edgeMarks w (.inl i,b)) = _
    rw [Fintype.sum_unique]
    exact g.law b (fun t => w t (.inl i,b))
  | inr i => rfl

omit [Fintype M] [Fintype U] [Fintype X] in
theorem marks_vertex (G : X → Ports (M ⊕ U)) (x : X) :
    siteMarks (portList K G) w x =
      ∑ j : K, siteMarks G (fun t => g.sheet (w t) j) x := by
  unfold siteMarks
  erw [Fintype.sum_sigma]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => g.marks_at w ((G x).edge i) ((G x).sign i)

end Grouping
end Holant.Layout.Compression.Sheets

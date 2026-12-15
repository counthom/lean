import Holant.SheetOutcomes

/-!
# A single copied network shared by all sectors and all measurement outcomes

Only the physical readout of each grouped wire depends on the sector
and on the outcome. All other wires occur separately on each copy.
-/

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
variable [DecidableEq M] [DecidableEq U] (b : M → d.B) (l : 1 < p.size)

structure Copies (d : Device k Γ p.wire v) (ps : List Port) (l : 1 < p.size)
    (x : State (Fusion.wires M p q) G) where
  state : State ((togetherPort d l).types M q) (portList (J ⊕ J) G)
  available : Available k Γ state
  copied : (togetherPort d l).Copied x state
  read : ∀ b : M → d.B, ∀ j : Words d b, Reading d b l ps j

variable {x : State (Fusion.wires M p q) G}

omit [DecidableEq M] [DecidableEq U] in
theorem make_copies (a : d.Installed ps) (h : Available k Γ x) : Nonempty (Copies d ps l x) := by
  obtain ⟨z,f,g⟩ := (togetherPort d l).copy_graph h
  exact ⟨z,f,g,fun i j => (reading d i l a j).some⟩

namespace Copies
variable {d l} (t : Copies d ps l x) (c : Closed G) (b : M → d.B)

def child (j : Words d b) : Diagram X :=
  (t.read b j).replace (Sheets.closed (J ⊕ J) c) t.state

omit [DecidableEq M] [DecidableEq U] in
theorem supported (r : ∀ i, q i ∈ ps) (a : Ready k Γ ps) (j : Words d b) :
    Diagram.SupportedOn k Γ ps (t.child c b j) :=
  (t.read b j).supported _ _ t.available (fun i => r i.2) a

omit [DecidableEq M] [DecidableEq U] in
theorem arity (j : Words d b) (i : X) :
    (t.child c b j).arity i ≤ Fintype.card (J ⊕ J) * Fintype.card (G i).I :=
  Sheets.arity G i

theorem outcome (j : Words d b) : (t.child c b j).scalar =
    firstValue (p := onEdges M p) (fun _ => d) b (Fusion.cut c x) j j := by
  rw [child,Converters.scalar,(togetherPort d l).cut_copies t.copied,aligned_close d b l]
  rfl

theorem power : (∑ j, (t.child c b j).scalar) =
    sectorValue d b (Fusion.cut c x) ^ Fintype.card (J ⊕ J) := by
  simp_rw [t.outcome]
  exact first_power (p := onEdges M p) (fun _ => d) b (Fusion.cut c x)

end Copies
end Holant.Layout.Compression.Sheets

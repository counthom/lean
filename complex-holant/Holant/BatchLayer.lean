import Holant.BatchArrangement

/-!
# The scalar of each sector as a sum over smaller physical graphs

All children of one sector use the same grouping and vertex tensors.
Only the name of the one-dimensional output and its two converters
vary with the chosen lines.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression.Fusion
open Classical Replica Residual Network Tower Measurement Measurement.Closing Measurement.Device

variable {M U X T Y : Type} [Fintype M] [Fintype U] [Fintype X]
    {p : Port} {q : U → Port} {G : X → Ports (M ⊕ U)}
    {k : Subfield ℂ} {Γ : Menu} {ps : List Port}
variable [DecidableEq M] [DecidableEq U]
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    (d : Device k Γ p.wire v) (b : M → d.B)
open Residual.Scaling.Words
variable [DecidableEq X] {m : ℕ} {c : Closed G} {x : State (wires M p q) G}

structure Layer (d : Device k Γ p.wire v) (ps : List Port) (b : M → d.B) (c : Closed G)
    (x : State (wires M p q) G) (m : ℕ) where
  arrangement : Arrangement d b c m
  state : State (enlarged M p q) (collectPorts G arrangement.group)
  available : Available k Γ state
  constructed : Batched c arrangement.group arrangement.perm x state
  boundary : cut (c.collect arrangement.group) state =
    auxiliary (cut c x) (dummy (coords M p) arrangement.perm (fun _ => rfl))
  choose : ∀ j, Readout d b ps j

theorem make_layer [Nonempty M] (c : Closed G) (h : Degree G m) (u : Available k Γ x)
    (g : Has k Γ p.wire 1) (a : d.Installed ps) : Nonempty (Layer d ps b c x m) := by
  obtain ⟨r⟩ := arrange d b c h
  obtain ⟨z,f,l,e⟩ := batch_cut r.localPairs u g
  exact ⟨r,z,f,l,e,fun j => (readout d b a j).some⟩

namespace Layer
variable {d b} (r : Layer d ps b c x m)

def child (j : Rays d b) : Diagram X :=
  (r.choose j).replace (c.collect r.arrangement.group) r.state

omit [DecidableEq M] in
theorem supported (t : ∀ i, q i ∈ ps) (w : Ready k Γ ps) (j : Rays d b) :
    Diagram.SupportedOn k Γ ps (r.child j) :=
  (r.choose j).supported _ _ r.available t w

omit [DecidableEq M] in
theorem decrease [Nonempty M] (l : 1 < p.size) (j : Rays d b) :
    (r.child j).potential < ∑ e, 3 ^ (wires M p q e).size :=
  (r.choose j).drop _ _ l

omit [DecidableEq M] in
theorem arity (h : Degree G m) (j : Rays d b) (i : X) :
    (r.child j).arity i ≤ capacity d m * m :=
  h.collect r.arrangement.small i

theorem outcome (j : Rays d b) :
    (r.child j).scalar = summand d b (cut c x) r.arrangement.perm j :=
  readout_value d b c x r.boundary _ (r.choose j)

theorem sum :
    sectorValue d b (cut c x) = (∑ j, (r.child j).scalar) / r.arrangement.factor := by
  simp_rw [r.outcome]
  exact r.arrangement.recover _

end Layer
end Holant.Layout.Compression.Fusion

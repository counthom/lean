import Holant.BatchLocations

/-!
# Choosing compatible groupings for all sector assignments

The capacity depends only on the finite sector alphabet of the device
and on the degree bound. It is fixed before the graph. The matching
preserves the assigned sectors and pairs the dummy ends locally.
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

def capacity (m : ℕ) := (Batch.uniform_degree d.B m).choose

structure Arrangement (d : Device k Γ p.wire v) (b : M → d.B) (c : Closed G) (m : ℕ) where
  group : X → X
  perm : Equiv.Perm M
  starts : Finset M
  small : Small group (capacity d m)
  localPairs : Inside c group perm
  same : ∀ i, b (perm i) = b i
  cycles : Starts perm starts

omit [DecidableEq U] [DecidableEq M] [Fintype U] in
theorem arrange [Nonempty M] (c : Closed G) (h : Degree G m) :
    Nonempty (Arrangement d b c m) := by
  let : Nonempty X := ⟨endpointOf c false (Classical.arbitrary M)⟩
  obtain ⟨a,σ,s,u⟩ := (Batch.uniform_degree d.B m).choose_spec
    b (endpointOf c false) (endpointOf c true) (profile_bound c b h)
  obtain ⟨f,w,g⟩ := representatives a s
  obtain ⟨t,r⟩ := Starts.exist σ
  exact ⟨f,σ,t,w,fun i => g _ _ (u i).1,fun i => (u i).2,r⟩

def sectorValue (A : Open (coords M p)) :=
  (restricted (p := onEdges M p) (fun _ => d) b A).trace

omit [DecidableEq X] in
theorem sector_total (c : Closed G) (x : State (wires M p q) G) :
    (∑ t : M → d.B, sectorValue d t (cut c x)) = closedValue x :=
  (sum_restricted (p := onEdges M p) (fun _ => d) (cut c x)).trans (cut_value c x)

namespace Arrangement
variable {d b} (r : Arrangement d b c m)

def factor := dimensions (fun i => d.D (b i)) r.starts

omit [Fintype M] [Fintype U] [DecidableEq M] [DecidableEq U] in
theorem factor_ne : r.factor ≠ 0 := dimensions_ne _ _

omit [Fintype U] [DecidableEq U] in
theorem recover (A : Open (coords M p)) :
    sectorValue d b A = (∑ j, summand d b A r.perm j) / r.factor :=
  Device.ordinary r.perm (q := fun _ : d.B => p) (fun _ => d) (fun i => i) b r.same A r.cycles

end Arrangement
end Holant.Layout.Compression.Fusion

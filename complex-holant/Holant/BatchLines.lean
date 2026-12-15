import Holant.BatchConverters

/-!
# Graphs for individual outcomes of the opposite measurement

The device is chosen once for the port. The sector and outcome may
differ on each edge. The converters are the actual named diagrams.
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

abbrev Rays := ∀ i, d.G (b i)

def proj (j : Rays d b) (i : M) : Sq (paired p).ι :=
  d.S.mixed d.P ⟨b i,j i⟩

abbrev Readout (ps : List Port) (j : Rays d b) :=
  Converters k Γ ps (paired p) (proj d b j)

omit [Fintype M] [DecidableEq M] in
theorem readout (g : d.Installed ps) (j : Rays d b) : Nonempty (Readout d b ps j) := by
  choose r u s c using fun i => g.mixed ⟨b i,j i⟩
  exact ⟨r,u,s,fun i => (c i).some⟩

abbrev onEdges (M : Type) (p : Port) (_ : M) := p

def summand (A : Open (coords M p)) (σ : Equiv.Perm M) (j : Rays d b) :=
  matched (p := onEdges M p) (fun _ => d) b A σ (fun _ => rfl) j j

theorem summand_eq (A : Open (coords M p)) (σ : Equiv.Perm M) (j : Rays d b) :
    summand d b A σ j =
      close (auxiliary A (dummy (coords M p) σ (fun _ => rfl))) (proj d b j) := by
  unfold summand matched term
  apply congrArg (close _)
  exact funext fun i => ((d.S.mixed_partial d.P).idempotent ⟨b i,j i⟩).eq

variable [DecidableEq X] (c : Closed G) (x : State (wires M p q) G)
    {a : X → X} {σ : Equiv.Perm M} {z : State (enlarged M p q) (collectPorts G a)}

theorem readout_value
    (e : cut (c.collect a) z = auxiliary (cut c x) (dummy (coords M p) σ (fun _ => rfl)))
    (j : Rays d b) (r : Readout d b ps j) :
    (r.replace (c.collect a) z).scalar = summand d b (cut c x) σ j := by
  rw [Converters.scalar,e,summand_eq]

end Holant.Layout.Compression.Fusion

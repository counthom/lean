import Holant.MixedPairs

/-! # A bounded pairing for all types, also for the empty graph -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces.Pairs
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Measurement.Closing Residual.Scaling.Words
variable {M U X I : Type} [Fintype M] [Fintype U] [Fintype X] {Γ : Menu} {k : Subfield ℂ}
    {q : I → Port} {t : M → I} {Q : U → Port} {G : X → Ports (M ⊕ U)}
    {σ : Equiv.Perm M} (ht : ∀ i, t (σ i) = t i)
open Fusion
variable [DecidableEq X] {c : Compression.Closed G} {a : X → X} {x : State (input q t Q) G}

theorem pair_entry {z : State (output q t Q) (collectPorts G a)}
    (h : ∀ v, raw z v = raw x (omitExtra v) * ∏ i, link ht i v) :
    pairedEntry (P := portAt q t) (dummy (ambient q t) σ (sizes σ (Device.physical q) t ht))
      x z := by
  intro w
  ext u v
  have e : omitExtra (q := q) (t := t) (patch (P := doubled (portAt q t)) u v w) =
      patch (P := portAt q t) (fun i => (u i).1) (fun i => (v i).1) w := by
    funext ⟨i,b⟩
    cases i <;> cases b <;> rfl
  rw [slice,of_apply,h,e]
  rfl

variable [Fintype I] [DecidableEq I] {m : ℕ}

def capacity (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) :=
  (Batch.uniform_degree I m).choose

structure Plan (t : M → I) (c : Compression.Closed G) (m : ℕ) where
  group : X → X
  perm : Equiv.Perm M
  starts : Finset M
  small : Small group (capacity I m)
  localPairs : Inside c group perm
  same : ∀ i, t (perm i) = t i
  cycles : Starts perm starts

omit [Fintype U] in
theorem arrange (t : M → I) (c : Compression.Closed G) (h : Degree G m) :
    Nonempty (Plan t c m) := by
  obtain ⟨a,σ,s,u⟩ := (Batch.uniform_degree I m).choose_spec
    t (endpointOf c false) (endpointOf c true) (profile_bound c t h)
  obtain ⟨v,r⟩ := Starts.exist σ
  rcases isEmpty_or_nonempty X with z|z
  · exact ⟨id,σ,v,fun i => isEmptyElim i,fun i => isEmptyElim (endpointOf c false i),
      fun i => (u i).2,r⟩
  obtain ⟨f,w,g⟩ := representatives a s
  exact ⟨f,σ,v,w,fun i => g _ _ (u i).1,fun i => (u i).2,r⟩

theorem Plan.build (r : Plan t c m) (u : Available k Γ x) (g : ∀ i, Has k Γ (q (t i)).wire 1) :
    ∃ z : State (output q t Q) (collectPorts G r.group), Available k Γ z ∧
      (∀ y v, tensor z y (restrictEnds (collectPorts G r.group) v y) = combine r.same x r.group c y v) ∧
      pairedEntry (P := portAt q t)
        (dummy (ambient q t) r.perm (sizes r.perm (Device.physical q) t r.same)) x z := by
  obtain ⟨z,h,b,d⟩ := batch r.same r.localPairs u g
  exact ⟨z,h,b,pair_entry r.same d⟩

end Holant.Layout.Network.Faces.Pairs

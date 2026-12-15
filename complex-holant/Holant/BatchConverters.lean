import Holant.BatchPairing

/-!
# Resolving exactly the chosen edges

Use an installed output on the left summand and the identity on the
right summand. All unmeasured ports keep their original names.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression.Fusion
open Classical Replica Residual Network Tower Measurement Measurement.Closing Measurement.Device

variable {M U X T Y : Type} [Fintype M] [Fintype U] [Fintype X]
    {p : Port} {q : U → Port} {G : X → Ports (M ⊕ U)}
    {k : Subfield ℂ} {Γ : Menu} {ps : List Port}
variable [DecidableEq M] [DecidableEq U]

structure Converters (k : Subfield ℂ) (Γ : Menu) (ps : List Port) (p : Port)
    (K : M → Sq p.ι) where
  dest : M → Port
  member : ∀ i, dest i ∈ ps
  size : ∀ i, (dest i).size = 1
  output : ∀ i, Output k Γ p (dest i) (K i)

namespace Converters
variable {K : M → Sq p.ι} (d : Converters k Γ ps p K) (q : U → Port)

abbrev types := Sum.elim d.dest q

def put : Rect (wires M p q) (d.types q)
  | .inl i => (d.output i).E
  | .inr j => (1 : Sq (q j).ι)

def read : Rect (d.types q) (wires M p q)
  | .inl i => (d.output i).R
  | .inr j => (1 : Sq (q j).ι)

omit [Fintype M] [Fintype U] [DecidableEq M] [DecidableEq U] in
theorem compose :
    (fun e => d.put q e * d.read q e) = insertions (p := p) q K := by
  funext e
  cases e with
  | inl i => exact (d.output i).image
  | inr j => exact Matrix.one_mul (1 : Sq (q j).ι)

variable {q} (c : Closed G) (x : State (wires M p q) G)

def replace : Diagram X :=
  ⟨M ⊕ U,d.types q,G,c,push (both (d.put q) (d.read q)) x⟩

omit [DecidableEq M] [DecidableEq U] in
theorem supported (h : Available k Γ x) (t : ∀ i, q i ∈ ps) (r : Ready k Γ ps) :
    Diagram.SupportedOn k Γ ps (d.replace c x) := by
  refine ⟨h.encode (J := d.put q) (L := d.read q) ?_ ?_,?_⟩
  · rintro (i|j)
    · exact coneMap_of_has (d.output i).put
    exact coneMap_of_has (r _ (t j))
  · rintro (i|j)
    · exact coneMap_of_has (d.output i).read
    exact coneMap_of_has (r _ (t j))
  rintro (i|j)
  · exact d.member i
  exact t j

theorem scalar :
    (d.replace c x).scalar = close (cut c x) K := by
  have g := cut_push c x (d.put q) (d.read q)
  rw [d.compose,close_partial] at g
  exact g

omit [DecidableEq M] [DecidableEq U] in
theorem drop [Nonempty M] {r : Port} (l : 1 < r.size) :
    (d.replace c x).potential < ∑ e, 3 ^ (wires M r q e).size := by
  change (∑ e : M ⊕ U, (3 : ℕ) ^ (d.types q e).size) < _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine Nat.add_lt_add_right ?_ _
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => Nat.pow_lt_pow_right (by decide) ((d.size i).trans_lt l))

end Converters
end Holant.Layout.Compression.Fusion

import Holant.GraphBoundary

/-! # Realizing each diagonal term by a graph in the installed menu -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]

namespace Diagram
variable {D : Diagram X}
open Measurement Measurement.Closing Measurement.Device
variable [DecidableEq D.E] {I : D.E → Type} [∀ e, Fintype (I e)]
    {P : Lines (physical D.W) I}

omit [∀ e, Fintype (I e)] in
theorem output_value (h : Compression.Available k Γ D.state)
    (a : ∀ e, Outputs k Γ ps (D.W e) (P e))
    (r : ∀ e i, IsIdempotentElem (P e i)) (x : Boundary I) :
    ∃ (V : D.E → Port) (c : ∀ e, Output k Γ (D.W e) (V e) (P e (x e))),
      (∀ e, (V e).size = 1) ∧
      SupportedOn k Γ ps (D.converted V (fun e => (c e).E) (fun e => (c e).R)) ∧
      (D.converted V (fun e => (c e).E) (fun e => (c e).R)).scalar =
        term (cutTensor D.closed D.state) P x x := by
  choose V m s b using fun e => a e (x e)
  let c := fun e => (b e).some
  refine ⟨V,c,s,⟨h.encode (fun e => coneMap_of_has (c e).put)
    (fun e => coneMap_of_has (c e).read),m⟩,?_⟩
  exact (cut_push D.closed D.state (fun e => (c e).E) (fun e => (c e).R)).trans
    (congrArg (close (cutTensor D.closed D.state))
      (funext fun e => (c e).image.trans (r e (x e)).eq.symm))

theorem resolve_graph (h : Compression.Available k Γ D.state)
    (a : ∀ e, Outputs k Γ ps (D.W e) (P e))
    (r : ∀ e, Measurement.Resolution (P e)) :
    ∃ T : Boundary I → Diagram X, (∀ x, SupportedOn k Γ ps (T x)) ∧
      (∀ x e, ((T x).W e).size = 1) ∧
      (∀ x, (T x).scalar = term (cutTensor D.closed D.state) P x x) ∧
      D.scalar = ∑ x, (T x).scalar := by
  choose V c s u g using output_value h a (fun e => (r e).idempotent)
  refine ⟨fun x => D.converted (V x) (fun e => (c x e).E) (fun e => (c x e).R),
    u,s,g,?_⟩
  simp_rw [g]
  exact (cut_trace D.closed D.state).symm.trans (Closing.total _ r).symm

/-- Unselected bonds can be kept as identities. The comparison graph
may precede the addition of the auxiliary strands. -/
theorem partial_output {K : Rect D.W D.W} (h : Compression.Available k Γ D.state)
    (l : D.E → ℕ) (i : D.E) (u : 1 < l i)
    (a : ∀ e, (e ≠ i ∧ D.W e ∈ ps ∧ Has k Γ (D.W e).wire 1 ∧
        K e = 1 ∧ (D.W e).size ≤ l e) ∨
      (1 < l e ∧ ∃ q ∈ ps, q.size = 1 ∧ Nonempty (Output k Γ (D.W e) q (K e)))) :
    ∃ (V : D.E → Port) (c : ∀ e, Output k Γ (D.W e) (V e) (K e)),
      let T := D.converted V (fun e => (c e).E) (fun e => (c e).R)
      SupportedOn k Γ ps T ∧ T.scalar = close (cutTensor D.closed D.state) K ∧
      T.potential < ∑ e, 3 ^ l e := by
  have b (e : D.E) : ∃ q ∈ ps, q.size ≤ l e ∧ (e = i → q.size = 1) ∧
      Nonempty (Output k Γ (D.W e) q (K e)) := by
    rcases a e with ⟨n,m,g,z,w⟩|⟨t,q,m,s,c⟩
    · exact ⟨D.W e,m,w,fun f => (n f).elim,
        ⟨1,1,(Matrix.one_mul _).trans z.symm,Matrix.one_mul _,g,g⟩⟩
    exact ⟨q,m,s.le.trans t.le,fun _ => s,c⟩
  choose V m s z f using b
  let c := fun e => (f e).some
  refine ⟨V,c,⟨h.encode (fun e => coneMap_of_has (c e).put)
    (fun e => coneMap_of_has (c e).read),m⟩,?_,?_⟩
  · exact (cut_push D.closed D.state (fun e => (c e).E) (fun e => (c e).R)).trans
      (congrArg (close (cutTensor D.closed D.state)) (funext fun e => (c e).image))
  change (∑ e, (3 : ℕ) ^ (V e).size) < _
  exact Finset.sum_lt_sum (fun e _ => Nat.pow_le_pow_right (by decide) (s e))
    ⟨i,Finset.mem_univ _,Nat.pow_lt_pow_right (by decide) ((z i rfl).trans_lt u)⟩

end Diagram
end Holant.Tower

import Holant.BatchWires

/-!
# Realizing the batched tensors in the original menu

At each batch take the product of the original tensors and the
internal dummy identities. Counting signed marks proves that these
are exactly the slots of the enlarged graph.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression.Fusion
open Classical Replica Residual Network Tower Measurement Measurement.Closing Measurement.Device

variable {M U X T Y : Type} [Fintype M] [Fintype U] [Fintype X]
    {p : Port} {q : U → Port} {G : X → Ports (M ⊕ U)}
    {k : Subfield ℂ} {Γ : Menu} {ps : List Port}
variable [Fintype Y] [DecidableEq Y] (w : T → Ends (enlarged M p q))
    {c : Closed G} {a : X → Y} {σ : Equiv.Perm M} {x : State (wires M p q) G}

omit [Fintype Y] in
theorem batch_marks (h : Inside c a σ) (y : Y) :
    siteMarks (collectPorts G a) w y =
      (∑ i : {i // a i = y}, siteMarks G (fun t => forget (w t)) i.val) +
      (∑ i : {i // loc c a i false = y}, linkMarks w σ i.val) := by
  rw [collected_marks, fiber_marks c, fiber_marks c, links_by_batch w σ c a h]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type]
  rw [add_right_comm]
  apply congrArg (· + _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [extra_marks]
  unfold loc
  split <;> simp

def response (x : State (wires M p q) G) (a : X → Y) (c : Closed G)
    (σ : Equiv.Perm M) (y : Y) (t : T) : ℂ :=
  (∏ i : {i // a i = y}, tensor x i.val (restrictEnds G (forget (w t)) i.val)) *
    ∏ i : {i // loc c a i false = y}, link w σ i.val t

omit [Fintype Y] in
theorem batch_realized (h : Inside c a σ) (u : Available k Γ x) (g : Has k Γ p.wire 1)
    (y : Y) : Realized k Γ (siteMarks (collectPorts G a) w y) (response w x a c σ y) := by
  rw [batch_marks w h]
  exact (Realized.product _ _ (fun i : {i // a i = y} =>
    u.respond (fun t => forget (w t)) i.val)).mul
      (Realized.product _ _ (fun i : {i // loc c a i false = y} => link_realized w σ g i.val))

theorem batch_graph (h : Inside c a σ) (u : Available k Γ x) (g : Has k Γ p.wire 1) :
    ∃ z : State (enlarged M p q) (collectPorts G a), Available k Γ z ∧
      (∀ y t, tensor z y (restrictEnds (collectPorts G a) (w t) y) = response w x a c σ y t) ∧
      ∀ t, (∏ y, tensor z y (restrictEnds (collectPorts G a) (w t) y)) =
        (∏ i, tensor x i (restrictEnds G (forget (w t)) i)) * ∏ i, link w σ i t := by
  obtain ⟨z,r,s⟩ := synthesize w _ (batch_realized w h u g)
  refine ⟨z,r,s,fun t => ?_⟩
  simp only [s,response,Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·)
    (prod_fibers a (fun i => tensor x i (restrictEnds G (forget (w t)) i)))
    (prod_fibers (fun i => loc c a i false) (fun i => link w σ i t))

end Holant.Layout.Compression.Fusion

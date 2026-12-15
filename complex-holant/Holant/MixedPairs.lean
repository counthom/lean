import Holant.MixedLinks

/-! # Constructing the mixed opposite graph by local batch contractions -/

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

omit [Fintype U] [Fintype X] in
theorem links_by_group (q : I → Port) (Q : U → Port) (t : M → I)
    (h : Inside c a σ) (y : X) :
    (∑ i : {i // loc c a i false = y}, linkMarks q Q t σ i.val) =
      ∑ i, ∑ b, if loc c a i b = y then extra (q := q) (Q := Q) (t := t) i b else 0 := by
  let f (i : M) := if loc c a i true = y then extra (q := q) (Q := Q) (t := t) i true else 0
  rw [fiber_sum (fun i => loc c a i false) y (linkMarks q Q t σ)]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib]
  rw [← Equiv.sum_comp σ f,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [f,h i,linkMarks]
  split <;> simp [add_comm]

theorem group_marks (q : I → Port) (Q : U → Port) (t : M → I) (h : Inside c a σ) (y : X) :
    siteMarks (collectPorts G a) (id : Values q t Q → _) y =
      (∑ i : {i // a i = y}, siteMarks G (omitExtra (q := q) (Q := Q) (t := t)) i.val) +
      (∑ i : {i // loc c a i false = y}, linkMarks q Q t σ i.val) := by
  rw [collected_marks, fiber_marks c, fiber_marks c,links_by_group q Q t h]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type]
  rw [add_right_comm]
  apply congrArg (· + _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [added]
  unfold loc
  split <;> simp

def combine (x : State (input q t Q) G) (a : X → X) (c : Compression.Closed G)
    (y : X) (v : Values q t Q) : ℂ :=
  (∏ i : {i // a i = y}, tensor x i.val (restrictEnds G (omitExtra v) i.val)) *
    ∏ i : {i // loc c a i false = y}, link ht i.val v

theorem batch (h : Inside c a σ) (u : Available k Γ x)
    (g : ∀ i, Has k Γ (q (t i)).wire 1) :
    ∃ z : State (output q t Q) (collectPorts G a), Available k Γ z ∧
      (∀ y v, tensor z y (restrictEnds (collectPorts G a) v y) = combine ht x a c y v) ∧
      ∀ v, raw z v = raw x (omitExtra v) * ∏ i, link ht i v := by
  have b (y : X) : Realized k Γ (siteMarks (collectPorts G a) (id : Values q t Q → _) y)
      (combine ht x a c y) := by
    rw [group_marks q Q t h]
    exact (Realized.product _ _ (fun i : {i // a i = y} =>
      u.respond omitExtra i.val)).mul (Realized.product _ _
        (fun i : {i // loc c a i false = y} => realized ht g i.val))
  obtain ⟨z,r,s⟩ := synthesize id _ b
  refine ⟨z,r,s,fun v => ?_⟩
  simp only [id_eq] at s
  simp only [raw,s,combine,Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·)
    (prod_fibers a (fun i => tensor x i (restrictEnds G (omitExtra v) i)))
    (prod_fibers (fun i => loc c a i false) (fun i => link ht i v))

end Holant.Layout.Network.Faces.Pairs

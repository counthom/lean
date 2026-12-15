import Holant.BatchSynthesis

/-!
# Cutting only the selected edges

First separate the two sorts of boundary coordinates. The second sort
is closed by the identity. All these operations leave one tensor on the
chosen edges, to which both measurements will be applied.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression.Fusion
open Classical Replica Residual Network Tower Measurement Measurement.Closing Measurement.Device

variable {M U X T Y : Type} [Fintype M] [Fintype U] [Fintype X]
    {p : Port} {q : U → Port} {G : X → Ports (M ⊕ U)}
    {k : Subfield ℂ} {Γ : Menu} {ps : List Port}
variable [DecidableEq M] [DecidableEq U]

abbrev coords (M : Type) (p : Port) := fun _ : M => p.ι

def merge (p : Port) (q : U → Port) (u : M → p.ι) (w : Boundary (physical q)) :
    Boundary (physical (wires M p q))
  | .inl i => u i
  | .inr j => w j

def joint (M : Type) (p : Port) (q : U → Port) :
    (M → p.ι) × Boundary (physical q) ≃ Boundary (physical (wires M p q)) where
  toFun z := merge p q z.1 z.2
  invFun x := (fun i => x (.inl i),fun j => x (.inr j))
  left_inv _ := rfl
  right_inv := by intro x; funext e; cases e <;> rfl

def insertions (q : U → Port) (K : M → Sq p.ι) : Rect (wires M p q) (wires M p q)
  | .inl i => K i
  | .inr _ => 1

variable (A : Open (physical (wires M p q)))

def partialTrace (A : Open (physical (wires M p q))) : Open (coords M p) :=
  of fun u v => ∑ w, A (merge p q u w) (merge p q v w)

theorem partial_total : (partialTrace A).trace = A.trace := by
  rw [Matrix.trace, Matrix.trace,← (joint M p q).sum_comp (diag A),Fintype.sum_prod_type]
  rfl

omit [DecidableEq M] [DecidableEq U] in
theorem inserted_entry (K : M → Sq p.ι) (x y : M → p.ι) (u v : Boundary (physical q)) :
    (∏ i, insertions (p := p) q K i (merge p q x u i) (merge p q y v i)) =
       (∏ i, K i (x i) (y i)) * (1 : Sq (Boundary (physical q))) u v := by
  rw [Fintype.prod_sum_type]
  apply congrArg ((∏ i, K i (x i) (y i)) * ·)
  exact congrArg (fun Z : Sq (Boundary (physical q)) => Z u v)
    (across_one (V := physical q))

theorem close_partial (K : M → Sq p.ι) :
    close A (insertions (p := p) q K) = close (partialTrace A) K := by
  rw [close_expand,close_expand,← (joint M p q).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [partialTrace,of_apply,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (joint M p q).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∑ v, A (merge p q x u) (merge p q y v) * ∏ i,
    insertions (p := p) q K i (merge p q y v i) (merge p q x u i)) = _
  simp only [inserted_entry (p := p) (q := q)]
  simp [Matrix.one_apply]

def cut (c : Closed G) (x : State (wires M p q) G) : Open (coords M p) :=
  partialTrace (cutTensor c x)

theorem cut_value (c : Closed G) (x : State (wires M p q) G) :
    (cut c x).trace = closedValue x :=
  (partial_total _).trans (cut_trace c x)

end Holant.Layout.Compression.Fusion

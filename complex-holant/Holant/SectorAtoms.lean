import Holant.Partial

/-!
# Grouping equivalent minimal projections

Two indices are identified precisely when a partial isometry in the algebra
connects them. The second representation uses the same quotient.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
  {F : I → Matrix B A ℂ} {P p t : Sq A} {Q q u : Sq B}

/-- Record the two decompositions before choosing bases in the
multiplicity spaces. -/
structure SectorAtoms (F : I → Matrix B A ℂ) (P : Sq A) (Q : Sq B)
    [DecidableEq A] [DecidableEq B] where
  X : Type
  S : X → Type
  [finX : Fintype X]
  [finS : ∀ x, Fintype (S x)]
  s₀ : ∀ x, S x
  p : ∀ x, S x → Sq A
  q : ∀ x, S x → Sq B
  balanced : Balanced F P Q
  atom : ∀ x i, Atom F P (p x i)
  paired : ∀ x i, Paired F (p x i) (q x i)
  orth : ∀ x y i j, (⟨x,i⟩ : Sigma S) ≠ ⟨y,j⟩ → p x i * p y j = 0
  total : (∑ x, ∑ i, p x i) = 1
  same : ∀ x y i j, (∃ T, Bridge F (p x i) (p y j) T) ↔ x = y

attribute [instance] SectorAtoms.finX SectorAtoms.finS

theorem Balanced.comm_both (h : Balanced F P Q) (g : Paired F p q)
    (e : P * p = p * P) : Q * q = q * Q := by
  have hn := h.normalize g
  rw [e, Matrix.mul_assoc, pd_mul_inv h.left, Matrix.mul_one] at hn
  have he := h.unique hn g
  calc Q * q = Q * q * Q⁻¹ * Q := by rw [Matrix.mul_assoc, pd_inv_mul h.right, Matrix.mul_one]
       _ = q * Q := by rw [he]

theorem Balanced.bridge_image {p' : Sq A} {q' : Sq B} (h : Balanced F P Q)
    (gp : Paired F p q) (gp' : Paired F p' q') (gt : Paired F t u)
    (g : Bridge F p p' t) : Bridge (adjFamily F) q q' u := by
  refine ⟨⟨_,gt.flip⟩, ?_, ?_, ?_, ?_⟩
  · have hs := gt.mul gt.adj
    rw [g.final] at hs
    exact h.unique hs gp
  · have hs := gt.adj.mul gt
    rw [g.initial] at hs
    exact h.unique hs gp'
  · have hs := gp.mul gt
    rw [g.left] at hs
    exact h.unique hs gt
  · have hs := gt.mul gp'
    rw [g.right] at hs
    exact h.unique hs gt

variable [DecidableEq A] [DecidableEq B]

theorem Balanced.group_atoms (h : Balanced F P Q) : Nonempty (SectorAtoms F P Q) := by
  obtain ⟨J,instJ,e,he,ho,hs⟩ := h.atoms
  choose f hf using fun i => (he i).linked
  let R : Setoid J :=
    { r := fun i j => ∃ T, Bridge F (e i) (e j) T
      iseqv := ⟨fun i => ⟨_,.refl (he i).proj (he i).linked⟩,
        by rintro i j ⟨T,ht⟩; exact ⟨_,ht.adj⟩,
        by rintro i j k ⟨T,ht⟩ ⟨S,hs⟩; exact ⟨_,ht.mul hs⟩⟩ }
  let π := Quotient.mk R
  let S := fun x => {i : J // π i = x}
  let finX := Fintype.ofFinite (Quotient R)
  let finS (x) := Fintype.ofFinite (S x)
  refine ⟨{ X := Quotient R, S := S, finX := finX, finS := finS,
            s₀ := fun x => ⟨x.out, x.out_eq⟩
            p := fun _ i => e i.val
            q := fun _ i => f i.val
            balanced := h
            atom := fun _ i => he i.val
            paired := fun _ i => hf i.val
            orth := ?_, total := ?_, same := ?_ }⟩
  · intro x y i j hn
    exact ho _ _ (fun hij => hn ((Equiv.sigmaFiberEquiv π).injective hij))
  · rw [← Fintype.sum_sigma (fun i : Sigma S => e i.2.val)]
    exact ((Equiv.sigmaFiberEquiv π).sum_comp e).trans hs
  · intro x y i j
    conv_rhs => rw [← i.property, ← j.property]
    exact ⟨fun hr => Quotient.sound (s := R) hr, fun hq => Quotient.exact hq⟩

namespace SectorAtoms
variable (d : SectorAtoms F P Q)

theorem proj_q (x) (i : d.S x) : OrthProj (d.q x i) :=
  d.balanced.proj_image (d.paired x i) (d.atom x i).proj

theorem ne_q (x) (i : d.S x) : d.q x i ≠ 0 := by
  intro h
  have he := (d.paired x i).flip
  rw [h] at he
  exact (d.atom x i).ne (d.balanced.flip.unique he .zero)

theorem comm_q (x) (i : d.S x) : Q * d.q x i = d.q x i * Q :=
  d.balanced.comm_both (d.paired x i) (d.atom x i).comm

theorem orth_q (x y) (i : d.S x) (j : d.S y) (h : (⟨x,i⟩ : Sigma d.S) ≠ ⟨y,j⟩) :
    d.q x i * d.q y j = 0 := by
  have he := (d.paired x i).mul (d.paired y j)
  rw [d.orth x y i j h] at he
  exact d.balanced.unique he .zero

theorem total_q : (∑ x, ∑ i, d.q x i) = 1 := by
  have he : Paired F (∑ x, ∑ i, d.p x i) (∑ x, ∑ i, d.q x i) :=
    .sum _ fun _ _ => .sum _ fun _ _ => d.paired _ _
  rw [d.total] at he
  exact d.balanced.unique he .one

theorem off (x y) (hne : x ≠ y) (i : d.S x) (j : d.S y) {Z : Sq A}
    (h : Linked F Z) : d.p x i * Z * d.p y j = 0 := by
  by_contra ht
  apply hne
  apply (d.same _ _ i j).mp
  have ha := d.atom x i
  have hb := d.atom y j
  apply bridge_of_nonzero d.balanced ha hb ((ha.linked.mul h).mul hb.linked) _ _ ht
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha.proj.idem]
  · rw [Matrix.mul_assoc, hb.proj.idem]

theorem matching (x) (i : d.S x) :
    ∃ (T : Sq A) (U : Sq B) (c : ℂ), 0 < c ∧
      Bridge F (d.p x i) (d.p x (d.s₀ x)) T ∧
      Bridge (adjFamily F) (d.q x i) (d.q x (d.s₀ x)) U ∧ Paired F T U ∧
      P * T = c • (T * P) ∧ Q * U = c • (U * Q) := by
  obtain ⟨T,hT⟩ := (d.same x x i (d.s₀ x)).mpr rfl
  obtain ⟨U,hU⟩ := hT.linked
  obtain ⟨c,hc,ht,hu⟩ := hT.weight d.balanced (d.atom _ _) (d.atom _ _) hU
  exact ⟨T,U,c,hc,hT,d.balanced.bridge_image (d.paired _ _) (d.paired _ _) hU hT,hU,ht,hu⟩

end SectorAtoms
end Holant

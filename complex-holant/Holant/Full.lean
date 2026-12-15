import Holant.OffDiagonal
import Holant.Recover

/-!
# The full-support case of the positive two-wire theorem

All intermediate names are obtained from a single list. We use (Q)
only for squared realignments in an image and for diagonal gates of
strictly positive classical tables.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B]
  {F : I → Matrix B A ℂ} {P : Sq A} {Q : Sq B} {d : SectorAtoms F P Q}
  {k : Subfield ℂ} [IsAlgClosed k] {Γ : Menu} {a : Bundle A} {b : Bundle B}

namespace Coordinates

variable (c : Coordinates d)
include c

theorem return_idempotent (hg : Γ.over k) (hq : NoQ k Γ) (h : Has k Γ (ends a) (gramOp F)) :
    gramOp F * gramOp F = gramOp F := by
  have : Nonempty A := a.nonempty
  have : Nonempty d.X := d.nonempty
  obtain ⟨Δ,r,ha,hk⟩ := c.expose_agreement hg h
  obtain ⟨Λ,n,s,l⟩ := Extends.labels d.sectors r.over hk ha
  have g : Labels k Λ n a d.e := l
  have q := hq.later (r.trans s).reach
  have hh := h.keep (r.trans s)
  have he (x) := c.local_eq g.over q hh x (g.project x)
  have ho (x y) (hne : x ≠ y) := c.off_zero q g hh x y hne
  apply super_ext
  intro Z
  have localEq (x y : d.X) (i : d.S x) (j : d.S y) :
      act (gramOp F * gramOp F) (d.p x i * Z * d.p y j) =
        act (gramOp F) (d.p x i * Z * d.p y j) := by
    by_cases hxy : x = y
    · subst y
      rw [← sq]
      exact c.diagonal_fixed x (he x) Z i j
    · let W := d.p x i * Z * d.p y j
      have hw : act (zone d.e x y) W = W := by
        unfold W
        rw [act_zone,← Matrix.mul_assoc,← Matrix.mul_assoc,d.ep,Matrix.mul_assoc _ (d.p y j),
          (d.e_proj y).reverse (d.atom y j).proj (d.ep y j)]
      have hz : act (gramOp F) W = 0 := by
        rw [← hw,← act_mul,ho _ _ hxy]
        apply flat_injective
        simp
      change act (gramOp F * gramOp F) W = act (gramOp F) W
      rw [act_mul (gramOp F),hz,act_zero]
  have hZ : Z = ∑ x, ∑ i, ∑ y, ∑ j, d.p x i * Z * d.p y j := by
    simp only [← Matrix.mul_sum,d.total,Matrix.mul_one,← Matrix.sum_mul,Matrix.one_mul]
  rw [hZ]
  simp only [act_sum,localEq]

end Coordinates

theorem Balanced.idempotent (e : Balanced F P Q) (hg : Γ.over k) (hq : NoQ k Γ)
    (h : Has k Γ (ends a) (gramOp F)) : gramOp F * gramOp F = gramOp F := by
  obtain ⟨d⟩ := e.group_atoms
  obtain ⟨c⟩ := d.coordinates
  exact c.return_idempotent hg hq h

/-- Faithful marginals. No choice of coordinates or analytic expression
is a hypothesis on the legal gate. -/
theorem NoQ.full (q : NoQ k Γ) (hg : Γ.over k) {R : Sq (A × B)}
    (h : Has k Γ (a ⊙ₕ b) R) (hr : R.PosSemidef)
    (ha : (act (transfer R)ᴴ 1).PosDef) (hb : (act (transfer R) 1).PosDef) :
    BlockForm R := by
  apply blockForm_of_idempotent hr ha hb
  have ht := h.transfer
  rw [transfer_pos hr] at ht
  rw [(margins_of_transfer hr).1] at ha
  rw [(margins_of_transfer hr).2] at hb
  obtain ⟨Δ,r,g⟩ := Extends.normalization hg ht ha hb
  exact (normalized_balanced ha hb).idempotent r.over (q.later r.reach) g

end Holant

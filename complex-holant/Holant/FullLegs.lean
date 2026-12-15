import Holant.SmallLegs
import Holant.MeasurementComplete

/-!
# Multiplicity one yields exchange on every original sector
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A I : Type} {a : Bundle A} [Fintype A] [DecidableEq A] [Fintype I]
  {k : Subfield ℂ} {P : I → Sq A} {S B : Subalgebra ℂ (Sq A)}
  {H : Submodule ℂ (Sq (A × A))} {L : Submodule ℂ (Sq (A × A × A))} {U : Super A A}

omit [Fintype I] in
theorem SameSectors.full {d : MatrixSystem B} (h : SameSectors P d.central)
    (w : ∀ x, Fintype.card (d.parts.W x) ≤ 1) (i : I) (X : Sq A) :
    P i * X * P i ∈ B := by
  obtain ⟨x,hx⟩ := h.forward i
  have sub : Subsingleton (d.parts.W x) := Fintype.card_le_one_iff_subsingleton.mp (w x)
  obtain ⟨r⟩ := d.parts.neW x
  have he (M : Sq (d.parts.W x)) : M = M r r • (1 : Sq (d.parts.W x)) := by
    ext a b
    rw [sub.elim a r,sub.elim b r,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one]
  rw [hx,d.central_eq,Matrix.mul_sum]
  refine B.sum_mem fun j _ => ?_
  rw [Matrix.sum_mul,Matrix.sum_mul]
  refine B.sum_mem fun l _ => ?_
  rw [← d.slot_read x l l,← d.slot_read x j j,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (d.read x l) X,← Matrix.mul_assoc (d.read x l * X),
    he (d.read x l * X * d.slot x j),Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,d.slot_read]
  exact B.smul_mem (d.mem x l j) _

omit [Fintype I] in
theorem spread_exchange (P : I → Sq A) (i : I) :
    spread (both P P i * realigned (1 : Super A A)) = through P i := by
  ext ⟨j,l⟩ ⟨r,s⟩
  simp only [spread,of_apply,mul_apply,exchange_entry]
  have e (x : A × A) : x.swap = (l,r) ↔ x = (r,l) := Prod.swap_eq_iff_eq_swap
  simp [e,both,through]

theorem Legs.exchange (v : Legs k Γ a S P H B U)
    (h : ThreeLevels k Ω Γ a S P H L)
    (w : ∀ (i : I) (X : Sq A), P i * X * P i ∈ B) (i) :
    both P P i * realigned (1 : Super A A) ∈ H := by
  have e : U * through P i = through P i := by
    apply super_ext
    intro X
    rw [act_mul,through,act_kron,transpose_transpose,v.projection.fixes _ (w i X)]
  have he : both P P i * realigned U * both P P i =
      both P P i * realigned (1 : Super A A) := by
    apply uncouple_injective
    change spread _ = spread _
    rw [spread_corner,spread_exchange,show spread (realigned U) = U from rfl,
      Matrix.mul_assoc,e,h.one.sep.through.idem]
  rw [← he]
  exact h.two.mult _ (h.two.mult _ (h.two.has i) _ v.cell) _ (h.two.has i)

theorem ThreeLevels.exposed (h : ThreeLevels k Ω Γ a S P H L)
    (p : LevelPair S H) : ExposedPair k Γ a := by
  obtain ⟨J,g,j,F,x,f,s⟩ := h.axis.optimal.showable
  obtain ⟨D,u,l,M,y,m,rfl⟩ := h.two.family
  exact ⟨J,D,g,inferInstance,u,inferInstance,j,l,S,F,M,x.copies h.one.over,f,s,
    h.axis.optimal.faithful,y.copies h.one.over,m,p⟩

end Holant.Tower

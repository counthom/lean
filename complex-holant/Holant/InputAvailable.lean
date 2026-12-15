import Holant.PackedMaps

/-! # The smaller source is available in the fixed enlarged menu -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}
variable {J F : Rect W V} {L : Rect V W} {P Q : Rect W W} {c : Closed G}

theorem Available.keep (h : Available k Γ x) (t : Extends k Γ Δ) : Available k Δ x := by
  intro i
  obtain ⟨p,hp⟩ := h i
  exact ⟨p,hp.keep t⟩

theorem map_vector {A B : Type} [Fintype B] {a : Bundle A} {b : Bundle B}
    {M : Matrix A B ℂ} {z : B → ℂ} (h : ConeMap k Δ a b M) (g : InCone k Δ b z) :
    InCone k Δ a (M *ᵥ z) := by
  exact InCone.applyRight (a := b) (b := a) (y := fun j => M j.1 j.2) h g

theorem packed_apply {I : Type} [Fintype I] [DecidableEq I] {U D : I → Type}
    [∀ i, Fintype (D i)] {u : ∀ i, Bundle (U i)} {d : ∀ i, Bundle (D i)}
    {A : ∀ i, Matrix (U i) (D i) ℂ} {b : (∀ i, D i) → ℂ}
    (m : ∀ i, ConeMap k Δ (u i) (d i) (A i))
    (h : ∀ q : Packing d, InCone k Δ q.slots (b ∘ q.place.symm)) :
    ∃ p : Packing u, InCone k Δ p.slots ((across A *ᵥ b) ∘ p.place.symm) := by
  obtain ⟨p,q,r⟩ := packed_maps m
  have g : InCone k Δ p.slots (p.lift q A *ᵥ (b ∘ q.place.symm)) :=
    map_vector r (h q)
  have e : (b ∘ q.place.symm) ∘ q.place = b := by funext a; simp
  rw [Packing.act p q A,e] at g
  exact ⟨p,g⟩

theorem Available.convert (h : Available k Δ x) {D : Ops V W}
    (m : ∀ e s, ConeMap k Δ ((V e).wire.side s) ((W e).wire.side s) (D e s)) :
    Available k Δ (push D x) := by
  intro i
  rw [tensor_push]
  exact packed_apply (u := incidence V G i) (d := incidence W G i)
    (A := atPorts D G i) (fun j => m ((G i).edge j) ((G i).sign j)) (h.in_pack i)

theorem Available.encode (h : Available k Δ x)
    (r : ∀ e, ConeMap k Δ (W e).wire (V e).wire (J e))
    (l : ∀ e, ConeMap k Δ (V e).wire (W e).wire (L e)) :
    Available k Δ (push (both J L) x) := by
  apply h.convert
  intro e s
  cases s
  · exact (r e).transpose
  exact l e

end Holant.Layout.Compression

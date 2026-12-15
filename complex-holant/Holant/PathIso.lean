import Holant.PathRecurrence

/-!
# Transporting a full matrix algebra through a faithful relation

The local transport need not respect adjoints. Only the image as a
subalgebra must be adjoint-closed. The positive metric construction then
produces a unitary frame for the same algebra.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual Measurement

variable {P A D : Type} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]
  {L : Link P D} {H : Actions P} {K : Actions D}

def dual (H : Actions P) : Actions P := fun X => H Xᵀ

theorem Simple.dualize (h : Simple H) : Simple (dual H) ∧ degree (dual H) = degree H := by
  obtain ⟨E,e,d,n,T,h⟩ := h
  exact ⟨⟨E,e,d,n,_,h.dual⟩,(degree_eq h.dual).trans (degree_eq h).symm⟩

structure Isom (L : Link P D) (H : Actions P) (K : Actions D) : Prop where
  faithful : Faithful L
  forward : ∀ X, H X → ∃ Y, L X Y ∧ K Y
  backward : ∀ Y, K Y → ∃ X, L X Y ∧ H X

namespace Isom
variable (h : Isom L H K)
include h

theorem transport {X Y} (e : L X Y) : H X ↔ K Y := by
  constructor
  · intro hx
    obtain ⟨Z,t,hz⟩ := h.forward _ hx
    exact h.faithful.right t e ▸ hz
  · intro hy
    obtain ⟨Z,t,hz⟩ := h.backward _ hy
    exact h.faithful.left t e ▸ hz

theorem realizes [Fintype A] [DecidableEq A] {T : TraceEmbedding A D} (r : Realizes T K) :
    ∃ G : Sq A →ₐ[ℂ] Sq P, (∀ X, L (G X) (T.repr X)) ∧ ∀ X, H X ↔ X ∈ G.range := by
  choose F hf fh using fun X => h.backward _ ((r.image _).mpr ⟨X,rfl⟩)
  have he : F 1 = 1 := by
    have e := hf 1
    rw [r.unital] at e
    exact h.faithful.left e (by simpa using h.faithful.scalar 1)
  have hm (X Y) : F (X*Y) = F X * F Y := by
    have e := hf (X*Y)
    rw [T.mul] at e
    exact h.faithful.left e (h.faithful.mul (hf X) (hf Y))
  let G : Sq A →ₗ[ℂ] Sq P :=
    { toFun := F
      map_add' X Y := by
        have e := hf (X+Y)
        rw [map_add] at e
        exact h.faithful.left e (h.faithful.add (hf X) (hf Y))
      map_smul' z X := by
        have e := hf (z • X)
        rw [map_smul] at e
        exact h.faithful.left e (h.faithful.smul (hf X) z) }
  refine ⟨AlgHom.ofLinearMap G he hm,hf,fun X => ?_⟩
  constructor
  · intro hx
    obtain ⟨Y,e,hy⟩ := h.forward _ hx
    obtain ⟨Z,rfl⟩ := (r.image _).mp hy
    exact ⟨Z,h.faithful.left (hf Z) e⟩
  rintro ⟨Z,rfl⟩
  exact fh Z

theorem pull [Nonempty P] (r : Simple K) (closed : ∀ X, H X → H Xᴴ) :
    Simple H ∧ degree H = degree K := by
  obtain ⟨A,a,d,n,T,r⟩ := r
  obtain ⟨G,_,e⟩ := h.realizes r
  have hc : Factor.Closed G := fun X => (e _).mp (closed _ ((e _).mpr ⟨_,rfl⟩))
  obtain ⟨U,hu⟩ := hc.realize
  have hr : Realizes U H := ⟨hu.unital,hu.adjoint,fun X => (e X).trans (hu.image _)⟩
  exact ⟨⟨A,a,d,n,U,hr⟩,(degree_eq hr).trans (degree_eq r).symm⟩

end Isom
end Holant.Layout.Path

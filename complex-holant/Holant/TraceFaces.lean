import Holant.TargetDouble

/-! # Permutations and spectator traces at fixed words -/

open Matrix
noncomputable section
namespace Holant.Replica.SliceMap
open Classical Residual

variable {A B C D Z : Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {b : Bundle B} {c : Bundle C} {d : Bundle D} {z : Bundle Z}

theorem reindex {R : Z → Sq A} {e : A ≃ B}
    (h : SliceMap k Γ z a a R) (u : a.Perm b e) :
    SliceMap k Γ z b b (fun t => (R t).submatrix e.symm e.symm) := by
  unfold SliceMap at *
  exact (h.perm (.prod u (dual_perm u))).same (fun _ _ => rfl)

theorem reduce [Fintype B] {R : Z → Sq (A × B)}
    (h : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) R) :
    SliceMap k Γ z a a (fun t => partialLeft (R t)) := by
  unfold SliceMap at *
  rw [Bundle.dual_pair] at h
  exact h.interchange.trace

theorem right [Fintype C] {R : Z → Sq (A × B × C)}
    (h : SliceMap k Γ z (a ⊙ₕ b ⊙ₕ c) (a ⊙ₕ b ⊙ₕ c) R) :
    SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) (fun t => dropRight (R t)) :=
  (h.reindex (.symm (.assoc _ _ _))).reduce

theorem middle [Fintype B] {R : Z → Sq (A × B × C)}
    (h : SliceMap k Γ z (a ⊙ₕ b ⊙ₕ c) (a ⊙ₕ b ⊙ₕ c) R) :
    SliceMap k Γ z (a ⊙ₕ c) (a ⊙ₕ c) (fun t => dropMiddle (R t)) :=
  (h.reindex (.prod (.refl _) (.comm _ _))).right

theorem opposite_cone {R : Z → Sq (A × B)}
    (h : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) R) :
    SliceMap k Γ z (b ⊙ₕ a) (b ⊙ₕ a) (fun t => opposite (R t)) :=
  by
    have v := h.reindex (.comm a b)
    exact Slices.same v (fun _ _ => rfl)

end Holant.Replica.SliceMap

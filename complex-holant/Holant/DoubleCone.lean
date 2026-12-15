import Holant.DoubledImage
import Holant.TargetTriangle

/-!
# Doubling and crossing words by contractions

The cross test keeps the two words independent. For a doubled state
the two labels are identified before tracing the last group.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica.SliceMap
open Classical Residual

variable {A B C D Z : Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {b : Bundle B} {c : Bundle C} {d : Bundle D} {z : Bundle Z}

theorem separate {M : Z → Sq (A × B)} (h : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) M) :
    SliceMap k Γ z (ends a) (ends b).dual (fun t => doubled (M t)) := by
  unfold SliceMap at *
  rw [Bundle.dual_pair] at h
  rw [Bundle.dual_dual]
  exact h.interchange

theorem triple {M : Z → Sq (A × B × C)}
    (h : SliceMap k Γ z (a ⊙ₕ b ⊙ₕ c) (a ⊙ₕ b ⊙ₕ c) M) :
    SliceMap k Γ z (ends a ⊙ₕ ends b) (ends c).dual (fun t => doubleTriple (M t)) := by
  have g := h.separate
  unfold SliceMap ends at g ⊢
  rw [Bundle.dual_dual,Bundle.dual_pair] at g
  rw [Bundle.dual_dual]
  let e := (Bundle.Perm.assoc b c (b.dual ⊙ₕ c.dual)).trans
    ((Bundle.Perm.prod (.refl b) (((Bundle.Perm.assoc c b.dual c.dual).symm.trans
      (.prod (.comm c b.dual) (.refl c.dual))).trans (.assoc b.dual c c.dual))).trans
      (.symm (.assoc b b.dual (c ⊙ₕ c.dual))))
  exact ((g.perm (.prod (.refl _) e)).perm (.symm (.assoc _ _ _))).same (fun _ _ => rfl)

theorem independent [Fintype B] {M : Z → Matrix A B ℂ} {N : Z → Matrix B C ℂ}
    (h : SliceMap k Γ z a b M) (g : SliceMap k Γ z b c N) :
    SliceMap k Γ (z ⊙ₕ z) a c (fun t => M t.1 * N t.2) := by
  unfold SliceMap Slices at h g
  have p := h.perm (.symm (.assoc z a b.dual))
  have q := g.perm (((Bundle.Perm.assoc z b c.dual).symm.trans
    (.prod (.comm z b) (.refl c.dual))).trans (.assoc b z c.dual))
  exact ((p.join (i := b) q).interchange).same (fun _ => rfl)

variable [Fintype Z] [Fintype B] [Fintype C]

omit [Fintype B] in
theorem doubled_cone {M : Z → Sq (A × B × C)}
    (h : SliceMap k Γ z (a ⊙ₕ b ⊙ₕ c) (a ⊙ₕ b ⊙ₕ c) M)
    (s : StableCones k Γ) (e : CopyCone k Γ z) :
    SliceMap k Γ z (ends a ⊙ₕ ends b) (ends a ⊙ₕ ends b) (fun t => doubleState (M t)) :=
  h.triple.mul (h.triple.adjoint e s) e

theorem crossed {M : Z → Sq (A × B)}
    (h : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) M)
    (s : StableCones k Γ) (e : CopyCone k Γ z) :
    SliceMap k Γ (z ⊙ₕ z) (a ⊙ₕ a) (a ⊙ₕ a)
      (fun t => jointCross (M t.1) (M t.2)) :=
  (h.separate.independent (h.separate.adjoint e s)).realign

end Holant.Replica.SliceMap

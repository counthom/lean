import Holant.ConeIteration

/-!
# A common classical argument in a diagram cone

All operations preserve a single exposed label. In particular a positive
power on a family has the same exponent at every label.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica

variable {A B C D Z : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C} {d : Bundle D}
  {Γ : Menu} {k : Subfield ℂ} {z : Bundle Z}

def Slices (k : Subfield ℂ) (Γ : Menu) (z : Bundle Z) (a : Bundle A) (v : Z → A → ℂ) :=
  InCone k Γ (z ⊙ₕ a) (fun p => v p.1 p.2)

def SliceMap (k : Subfield ℂ) (Γ : Menu) (z : Bundle Z) (a : Bundle A) (b : Bundle B)
    (F : Z → Matrix A B ℂ) :=
  Slices k Γ z (a ⊙ₕ b.dual) (fun t p => F t p.1 p.2)

namespace Slices

variable {v w : Z → A → ℂ}

theorem same (h : Slices k Γ z a v) (e : ∀ t i, v t i = w t i) : Slices k Γ z a w :=
  (show v = w from funext fun t => funext (e t)) ▸ h

theorem perm {e : A ≃ B} (h : Slices k Γ z a v) (p : a.Perm b e) :
    Slices k Γ z b (fun t j => v t (e.symm j)) :=
  (InCone.perm h (.prod (.refl _) p)).same (fun _ => rfl)

theorem interchange {v : Z → (A × B) × (C × D) → ℂ}
    (h : Slices k Γ z ((a ⊙ₕ b) ⊙ₕ (c ⊙ₕ d)) v) :
    Slices k Γ z ((a ⊙ₕ c) ⊙ₕ (b ⊙ₕ d))
      (fun t p => v t ((p.1.1,p.2.1),(p.1.2,p.2.2))) := by
  let e := (Bundle.Perm.assoc a b (c ⊙ₕ d)).trans
    ((Bundle.Perm.prod (.refl a) (((Bundle.Perm.assoc b c d).symm.trans
      (.prod (.comm b c) (.refl d))).trans (.assoc c b d))).trans
      (.symm (.assoc a c (b ⊙ₕ d))))
  exact (h.perm e).same (fun _ _ => rfl)

theorem trace [Fintype B] {v : Z → A × B × B → ℂ}
    (h : Slices k Γ z (a ⊙ₕ b ⊙ₕ b.dual) v) :
    Slices k Γ z a (fun t i => ∑ j, v t (i,j,j)) := by
  unfold Slices at *
  exact ((h.perm (.symm (.assoc _ _ _))).trace (i := b)).same (fun _ => rfl)

variable [Fintype Z]

theorem forget (h : Slices k Γ z a v) {w : Z → ℂ} (e : InCone k Γ z.dual w) :
    InCone k Γ a (fun i => ∑ t, w t * v t i) :=
  (e.applyLeft h).same (fun _ => rfl)

theorem pin (h : Slices k Γ z a v) (e : Alphabet k Γ z) (t : Z) : InCone k Γ a (v t) := by
  apply InCone.same (h.forget (actual (e.pin false t)))
  intro i
  classical
  simp [delta]

theorem adjoint (h : Slices k Γ z a v) (e : CopyCone k Γ z) (s : StableCones k Γ) :
    Slices k Γ z a.dual (fun t i => star (v t i)) := by
  have g := s h
  rw [Bundle.dual_pair] at g
  apply InCone.same (InCone.join (i := z.dual) (by
    rw [Bundle.dual_dual]; exact e.two true true) g)
  intro p
  classical
  simp [delta]

theorem pair {w : Z → B → ℂ} (h : Slices k Γ z a v) (g : Slices k Γ z b w)
    (e : CopyCone k Γ z) : Slices k Γ z (a ⊙ₕ b) (fun t p => v t p.1 * w t p.2) := by
  have q := (InCone.pair h g).interchange
  have u : InCone k Γ (z ⊙ₕ (z ⊙ₕ z).dual) trip := by
    rw [Bundle.dual_pair]; exact e true false false
  apply InCone.same (u.join q)
  intro p
  classical
  simp [Fintype.sum_prod_type,trip,ite_and]

theorem join [Fintype B] {v : Z → A × B → ℂ} {w : Z → B × C → ℂ}
    (h : Slices k Γ z (a ⊙ₕ b.dual) v) (g : Slices k Γ z (b ⊙ₕ c) w)
    (e : CopyCone k Γ z) :
    Slices k Γ z (a ⊙ₕ c) (fun t p => ∑ j, v t (p.1,j) * w t (j,p.2)) := by
  have u := (h.pair (g.perm (.comm _ _)) e).interchange
  exact ((u.perm (.prod (.refl _) (.comm _ _))).trace).same (fun _ _ => rfl)

end Slices

namespace SliceMap

variable {F : Z → Matrix A B ℂ}

theorem transpose (h : SliceMap k Γ z a b F) :
    SliceMap k Γ z b.dual a.dual (fun t => (F t)ᵀ) := by
  unfold SliceMap at *
  rw [Bundle.dual_dual]
  exact (h.perm (.comm _ _)).same (fun _ _ => rfl)

variable [Fintype Z]

theorem mul [Fintype B] {G : Z → Matrix B C ℂ}
    (h : SliceMap k Γ z a b F) (g : SliceMap k Γ z b c G) (e : CopyCone k Γ z) :
    SliceMap k Γ z a c (fun t => F t * G t) :=
  (Slices.join h g e).same (fun _ _ => rfl)

theorem kron {G : Z → Matrix C D ℂ} (h : SliceMap k Γ z a b F)
    (g : SliceMap k Γ z c d G) (e : CopyCone k Γ z) :
    SliceMap k Γ z (a ⊙ₕ c) (b ⊙ₕ d) (fun t => F t ⊗ₖ G t) := by
  unfold SliceMap at *
  rw [Bundle.dual_pair]
  exact (h.pair g e).interchange

theorem adjoint (h : SliceMap k Γ z a b F) (e : CopyCone k Γ z) (s : StableCones k Γ) :
    SliceMap k Γ z b a (fun t => (F t)ᴴ) := by
  unfold SliceMap at *
  have g := h.adjoint e s
  rw [Bundle.dual_pair,Bundle.dual_dual] at g
  exact (g.perm (.comm _ _)).same (fun _ _ => rfl)

theorem sandwich (h : SliceMap k Γ z a b F) (e : CopyCone k Γ z) (s : StableCones k Γ) :
    SliceMap k Γ z (ends a) (ends b) (fun t => Holant.sandwich (F t)) :=
  h.kron (h.adjoint e s).transpose e

theorem pow [Fintype A] [DecidableEq A] {M : Z → Sq A} (h : SliceMap k Γ z a a M)
    (e : CopyCone k Γ z) (n : ℕ) : SliceMap k Γ z a a (fun t => M t ^ (n + 1)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    simp_rw [pow_succ _ (n+1)]
    exact ih.mul h e

end SliceMap
end Holant.Replica

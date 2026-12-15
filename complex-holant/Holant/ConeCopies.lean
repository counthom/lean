import Holant.ClassicalCone

/-!
# Copying in the cones before there are actual pins

The ternary tensors suffice for reversing slots, taking diagonals and
taking componentwise products. Complex conjugation follows by powers.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {A B C D : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C} {d : Bundle D}
  {Γ Δ : Menu} {k : Subfield ℂ} {x y : A → ℂ}

def CopyCone (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : Prop :=
  ∀ r s t, InCone k Γ (a.side r ⊙ₕ a.side s ⊙ₕ a.side t) trip

theorem copies_of_alphabet (h : Alphabet k Γ a) : CopyCone k Γ a :=
  fun r s t => actual (h.copy r s t)

namespace InCone

theorem same (h : InCone k Γ a x) (he : ∀ i, x i = y i) : InCone k Γ a y :=
  (funext he : x = y) ▸ h

theorem interchange {x : (A × B) × (C × D) → ℂ}
    (h : InCone k Γ ((a ⊙ₕ b) ⊙ₕ (c ⊙ₕ d)) x) :
    InCone k Γ ((a ⊙ₕ c) ⊙ₕ (b ⊙ₕ d))
      (fun p => x ((p.1.1,p.2.1),(p.1.2,p.2.2))) := by
  let e := (Bundle.Perm.assoc a b (c ⊙ₕ d)).trans
    ((Bundle.Perm.prod (.refl a) (((Bundle.Perm.assoc b c d).symm.trans
      (.prod (.comm b c) (.refl d))).trans (.assoc c b d))).trans
      (.symm (.assoc a c (b ⊙ₕ d))))
  have hh := h.perm e
  exact hh.same (fun _ => rfl)

theorem applyLeft [Fintype A] {y : A × B → ℂ}
    (h : InCone k Γ a.dual x) (g : InCone k Γ (a ⊙ₕ b) y) :
    InCone k Γ b (fun j => ∑ i, x i * y (i,j)) := by
  have hw : InCone k Γ (Bundle.empty ⊙ₕ a.dual) (fun p => x p.2) :=
    h.perm ((Bundle.Perm.unit _).symm.trans (.comm _ _)) |>.same (fun _ => rfl)
  exact (hw.join g).perm ((Bundle.Perm.comm _ _).trans (.unit _)) |>.same (fun _ => rfl)

theorem applyRight [Fintype A] {y : B × A → ℂ}
    (g : InCone k Γ (b ⊙ₕ a.dual) y) (h : InCone k Γ a x) :
    InCone k Γ b (fun j => ∑ i, y (j,i) * x i) := by
  have hw : InCone k Γ (a ⊙ₕ Bundle.empty) (fun p => x p.1) :=
    h.perm (Bundle.Perm.unit _).symm |>.same (fun _ => rfl)
  exact (g.join hw).perm (.unit _) |>.same (fun _ => rfl)

end InCone

namespace CopyCone

theorem keep (h : CopyCone k Γ a) (e : Extends k Γ Δ) : CopyCone k Δ a :=
  fun r s t => (h r s t).keep e

theorem dual (h : CopyCone k Γ a) : CopyCone k Γ a.dual := by
  intro r s t
  simp only [Bundle.side_dual]
  exact h _ _ _

theorem pair (h : CopyCone k Γ a) (g : CopyCone k Γ b) : CopyCone k Γ (a ⊙ₕ b) := by
  intro r s t
  simp only [Bundle.side_pair]
  have e := InCone.interchange ((h r s t).pair (g r s t))
  let σ := (Bundle.Perm.assoc (a.side s) (a.side t) (b.side s ⊙ₕ b.side t)).trans
    ((Bundle.Perm.prod (.refl _) (((Bundle.Perm.assoc (a.side t) (b.side s)
      (b.side t)).symm.trans (.prod (.comm _ _) (.refl _))).trans (.assoc _ _ _))).trans
      (.symm (.assoc _ _ _)))
  apply InCone.same (e.perm (.prod (.refl _) σ))
  exact fun z => (trip_pair z.1 z.2.1 z.2.2).symm

variable [Fintype A]

theorem ones (h : CopyCone k Γ a) : InCone k Γ a (fun _ => 1) := by
  apply InCone.same (InCone.trace (i := a) (h true true false))
  intro i
  simp [trip]

theorem two (h : CopyCone k Γ a) (s t) :
    InCone k Γ (a.side s ⊙ₕ a.side t) (fun i => delta i.1 i.2) := by
  apply InCone.same (InCone.applyLeft (a := a) h.dual.ones (h true s t))
  rintro ⟨i,j⟩
  by_cases he : i = j <;> simp [trip,delta,he]

theorem wire [DecidableEq A] (h : CopyCone k Γ a) : ConeMap k Γ a a 1 := by
  apply InCone.same (h.two true false)
  intro i
  simp [delta,one_apply]

theorem diagonalize [DecidableEq A] (h : CopyCone k Γ a) (hx : InCone k Γ a x) :
    ConeMap k Γ a a (diagonal x) := by
  apply InCone.same (InCone.applyRight (a := a)
    ((h true false false).perm (.symm (.assoc _ _ _))) hx)
  rintro ⟨i,j⟩
  by_cases he : i = j <;> simp [trip,he]

theorem read {M : Sq A} (h : CopyCone k Γ a) (hm : ConeMap k Γ a a M) :
    InCone k Γ a (fun i => M i i) := by
  have hv : InCone k Γ (a ⊙ₕ (a ⊙ₕ a.dual).dual) trip := by
    rw [Bundle.dual_pair,Bundle.dual_dual]
    exact h true false true
  apply InCone.same (InCone.applyRight hv (x := flat M) hm)
  intro i
  simp [Fintype.sum_prod_type,trip,flat,ite_and]

theorem pointwise (h : CopyCone k Γ a) (hx : InCone k Γ a x) (hy : InCone k Γ a y) :
    InCone k Γ a (fun i => x i * y i) := by
  apply InCone.same (InCone.applyRight (a := a) (h.diagonalize hx) hy)
  intro i
  simp [Matrix.diagonal_apply]

theorem conjugate (h : CopyCone k Γ a) (hx : InCone k Γ a x) :
    InCone k Γ a (fun i => star (x i)) := by
  exact (h.read ((h.diagonalize hx).power (PowerPoint.conjugate x))).same
    fun _ => diagonal_apply_eq _ _

end CopyCone

end Holant.Replica

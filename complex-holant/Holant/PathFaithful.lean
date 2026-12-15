import Holant.PathFrame

/-!
# Faithful actions at both ends of a transition
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual Measurement

variable {P A D : Type} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]

structure Faithful (L : Link P D) : Prop where
  left : ∀ {X Y Z}, L X Z → L Y Z → X = Y
  right : ∀ {X Y Z}, L X Y → L X Z → Y = Z
  scalar : ∀ z : ℂ, L (z • 1) (z • 1)
  mul : ∀ {X Y K N}, L X K → L Y N → L (X * Y) (K * N)
  add : ∀ {X Y K N}, L X K → L Y N → L (X + Y) (K + N)

theorem faithful [Fintype A] [DecidableEq A] {M : Matrix (P × A) D ℂ}
    (l : IsUnit (Join.flatten M * (Join.flatten M)ᴴ)) (r : ColumnFull M) :
    Faithful (Join.Carries M) where
  left h g := Join.faithful l (h.trans g.symm)
  right h g := r.cancel (h.symm.trans g)
  scalar z := by
    rw [Join.Carries,smul_kronecker,one_kronecker_one,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul,Matrix.mul_one]
  mul h g := h.mul g
  add h g := by
    unfold Join.Carries at *
    rw [add_kronecker,Matrix.add_mul,h,g,Matrix.mul_add]

theorem Faithful.scalar_iff {L : Link P D} (h : Faithful L) {X Y} (e : L X Y) :
    scalars X ↔ scalars Y := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,h.right e (h.scalar z)⟩
  rintro ⟨z,rfl⟩
  exact ⟨z,h.left e (h.scalar z)⟩

theorem Faithful.smul {L : Link P D} (h : Faithful L) {X Y} (e : L X Y) (z : ℂ) :
    L (z • X) (z • Y) := by
  simpa only [Matrix.smul_mul,Matrix.one_mul] using h.mul (h.scalar z) e

theorem Faithful.ident : Faithful (Eq : Link P P) where
  left h g := h.trans g.symm
  right h g := h.symm.trans g
  scalar _ := rfl
  mul := congrArg₂ _
  add := congrArg₂ _

theorem Faithful.comp [Fintype A] [DecidableEq A] {L : Link P A} {M : Link A D}
    (h : Faithful L) (g : Faithful M) : Faithful (L.comp M) where
  left := by
    rintro X Y Z ⟨B,hx,gx⟩ ⟨C,hy,gy⟩
    obtain rfl := g.left gx gy
    exact h.left hx hy
  right := by
    rintro X Y Z ⟨B,hx,gx⟩ ⟨C,hy,gy⟩
    obtain rfl := h.right hx hy
    exact g.right gx gy
  scalar z := ⟨_,h.scalar z,g.scalar z⟩
  mul := by
    rintro _ _ _ _ ⟨B,hx,gx⟩ ⟨C,hy,gy⟩
    exact ⟨_,h.mul hx hy,g.mul gx gy⟩
  add := by
    rintro _ _ _ _ ⟨B,hx,gx⟩ ⟨C,hy,gy⟩
    exact ⟨_,h.add hx hy,g.add gx gy⟩

variable {J : Type} [DecidableEq J] [Fintype J] {V : J → Type}
    [∀ j, Fintype (V j)]

theorem move_faithful {R : Matrix (∀ j, V j) D ℂ} (e : ColumnFull R) (j : J)
    [DecidableEq (V j)]
    (u : IsUnit (Join.flatten (sliceSite R j) * (Join.flatten (sliceSite R j))ᴴ)) :
    Faithful (moveRight R j) := by
  apply faithful (turn_left j e.marginal)
  apply ColumnFull.of_marginal
  apply (row_full_iff _).mpr
  intro X Y h
  apply (row_full_iff _).mp u
  ext a ⟨z,d⟩
  exact congrArg (fun M => M a (d,z)) h

end Holant.Layout.Path

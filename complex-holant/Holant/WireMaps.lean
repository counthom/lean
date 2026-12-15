import Holant.Structure
import Holant.Normalize
import Holant.ResidualRules

/-!
# Legal wiring at a positive gate

The adjoint of the transfer is a permutation of the original gate.
The adjoint of a general piece of wiring is never a rule.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B C D I : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C} {d : Bundle D}
  {Γ Δ Λ : Menu} {k : Subfield ℂ}

/-- Endomorphism bundle, with its positive slot first. -/
abbrev ends (a : Bundle A) : Bundle (A × A) := a ⊙ₕ a.dual

theorem Draw.interchange {x : (A × B) × (C × D) → ℂ}
    (h : Draw k Γ ((a ⊙ₕ b) ⊙ₕ (c ⊙ₕ d)) x) :
    Draw k Γ ((a ⊙ₕ c) ⊙ₕ (b ⊙ₕ d))
      (fun p => x ((p.1.1,p.2.1),(p.1.2,p.2.2))) := by
  let e := (Bundle.Perm.assoc a b (c ⊙ₕ d)).trans
    ((Bundle.Perm.prod (.refl a) (((Bundle.Perm.assoc b c d).symm.trans
      (.prod (.comm b c) (.refl d))).trans (.assoc c b d))).trans
      (.symm (.assoc a c (b ⊙ₕ d))))
  exact Draw.perm e h

theorem HasMap.transpose {M : Matrix A B ℂ} (h : HasMap k Γ a b M) :
    HasMap k Γ b.dual a.dual Mᵀ := by
  unfold HasMap
  rw [Bundle.dual_dual]
  exact Draw.swap h

theorem HasMap.mono {M : Matrix A B ℂ} (h : HasMap k Γ a b M) (he : Γ ⊆ Δ) :
    HasMap k Δ a b M := Draw.mono he h

theorem HasMap.over {M : Matrix A B ℂ} (h : HasMap k Γ a b M) (hg : Γ.over k) : Over k M :=
  fun i j => Draw.over h hg (i,j)

theorem HasMap.conjugate {M : Matrix A B ℂ} (h : HasMap k Γ b a Mᴴ) :
    HasMap k Γ a.dual b.dual (M.map star) := h.transpose

theorem HasMap.sandwich {M : Matrix A B ℂ} (h : HasMap k Γ a b M)
    (hg : HasMap k Γ b a Mᴴ) : HasMap k Γ (ends a) (ends b) (Holant.sandwich M) :=
  Draw.tensorMap h hg.transpose

theorem Has.sandwich {M : Sq A} (h : Has k Γ a M) (he : M.IsHermitian) :
    Has k Γ (ends a) (Holant.sandwich M) :=
  HasMap.sandwich h (by rw [he.eq]; exact h)

theorem Has.pow_succ [Fintype A] [DecidableEq A] {M : Sq A} (h : Has k Γ a M) (n : ℕ) :
    Has k Γ a (M ^ (n + 1)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [_root_.pow_succ]
    exact HasMap.mul ih h

theorem Has.pow [Fintype A] [DecidableEq A] {M : Sq A} (h : Has k Γ a M) {n : ℕ}
    (hn : 0 < n) : Has k Γ a (M ^ n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact h.pow_succ m

theorem Has.transfer {R : Sq (A × B)} (h : Has k Γ (a ⊙ₕ b) R) :
    HasMap k Γ (ends b) (ends a.dual) (Holant.transfer R) := by
  have hw := Draw.interchange (a := a) (b := b) (c := a.dual) (d := b.dual) h
  unfold HasMap ends
  rw [Bundle.dual_pair, Bundle.dual_dual]
  exact .perm (.comm _ _) hw

/-- Adjoint in a pair of matrix spaces when the coefficient array preserves
stars. Only the two internal flips and the block permutation are used. -/
theorem HasMap.star_adjoint {T : Super A B} (h : HasMap k Γ (ends b) (ends a) T)
    (hs : ∀ i j k l, star (T (j,i) (l,k)) = T (i,j) (k,l)) :
    HasMap k Γ (ends a) (ends b) Tᴴ := by
  unfold HasMap ends at h ⊢
  rw [Bundle.dual_pair, Bundle.dual_dual] at h ⊢
  have ht := Draw.perm (.comm _ _) h
  have he : Tᴴ = Matrix.of (fun i j => T (j.2,j.1) (i.2,i.1)) := by
    ext ⟨i,j⟩ ⟨r,s⟩
    exact hs s r j i
  rw [he]
  exact .perm (.prod (.comm _ _) (.comm _ _)) ht

theorem HasMap.krausAdj [Fintype I] {F : I → Matrix B A ℂ}
    (h : HasMap k Γ (ends b) (ends a) (kraus F)) :
    HasMap k Γ (ends a) (ends b) (kraus F)ᴴ :=
  h.star_adjoint (kraus_preserves F)

theorem HasMap.act_one [Fintype A] [DecidableEq A] {T : Super A B}
    (h : HasMap k Γ (ends b) (ends a) T) : Has k Γ b (act T 1) := by
  have he (i j) : act T 1 i j = ∑ r, T (i,j) (r,r) := by
    simp [act, square, mulVec, dotProduct, flat, Fintype.sum_prod_type, one_apply]
  have hw : Draw k Γ (ends b ⊙ₕ a.dual ⊙ₕ a.dual.dual) (fun p => T p.1 p.2) := h
  unfold Has HasMap
  simp only [he]
  exact Draw.trace hw

/-- A legal permutation realizing the inverse realignment. -/
def realigned (T : Sq (A × A)) : Sq (A × A) :=
  Matrix.of (realign (U := A) (R := ℂ) T)

theorem realigned_entry (T : Sq (A × A)) (i j l r) :
    realigned T (i,l) (j,r) = T (i,j) (r,l) := rfl

theorem Has.realign {T : Sq (A × A)} (h : Has k Γ (ends a) T) :
    Has k Γ (a ⊙ₕ a) (realigned T) := by
  unfold Has HasMap ends at h
  rw [Bundle.dual_pair, Bundle.dual_dual] at h
  exact Draw.interchange (Draw.perm (.prod (.refl _) (.comm _ _)) h)

/-- A list extension in which the old names remain unchanged. -/
structure Extends (k : Subfield ℂ) (Γ Δ : Menu) : Prop where
  reach : Reach k Γ Δ
  keep : Γ ⊆ Δ

theorem Extends.trans (h : Extends k Γ Δ) (e : Extends k Δ Λ) : Extends k Γ Λ :=
  ⟨h.reach.trans e.reach, List.Subset.trans h.keep e.keep⟩

theorem Extends.over (h : Extends k Γ Δ) : Δ.over k := h.reach.over

theorem HasMap.keep {M : Matrix A B ℂ} (h : HasMap k Γ a b M) (e : Extends k Γ Δ) :
    HasMap k Δ a b M := h.mono e.keep

theorem NoQ.later (h : NoQ k Γ) (e : Reach k Γ Δ) : NoQ k Δ :=
  fun _ r => h (e.trans r)

theorem Extends.power [Fintype A] [DecidableEq A] (hg : Γ.over k) {M N : Sq A}
    (h : Has k Γ a M) (p : PowerPoint M N) (hn : Over k N) :
    Extends k Γ (arrow a a N :: Γ) :=
  ⟨(Reach.start hg).power h p hn, List.subset_cons_of_subset _ (List.Subset.refl _)⟩

theorem Extends.inv [Fintype A] [DecidableEq A] (hg : Γ.over k) {M : Sq A}
    (h : Has k Γ a M) (hu : IsUnit M) : Extends k Γ (arrow a a M⁻¹ :: Γ) :=
  ⟨(Reach.start hg).matrixInverse h hu, List.subset_cons_of_subset _ (List.Subset.refl _)⟩

theorem Extends.sqrt [Fintype A] [DecidableEq A] [IsAlgClosed k]
    (hg : Γ.over k) {M : Sq A} (h : Has k Γ a M) (hp : M.PosSemidef) :
    Extends k Γ (arrow a a (CFC.sqrt M) :: Γ) :=
  ⟨(Reach.start hg).sqrt h hp, List.subset_cons_of_subset _ (List.Subset.refl _)⟩

end Holant

import Holant.DiagramField
import Holant.DiagramCone

/-!
# Invertible points of diagram cones are available

Restriction to the open set where the determinant is nonzero is justified
by a polynomial identity. The same derivation works for any finite list
of such points, since admission persists under extensions.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} {U : Type*} {c : U → I → ℂ}
  {Γ : Menu} {k : Subfield ℂ} {a : Bundle A} {b : Bundle B}

theorem PolyFn.det [Fintype A] [DecidableEq A] {F : U → Sq A}
    (h : ∀ i j, PolyFn c (fun x => F x i j)) : PolyFn c (fun x => (F x).det) := by
  choose p hp using h
  let M := Matrix.of p
  refine ⟨M.det, fun x => ?_⟩
  have he : (eval (c x)).mapMatrix M = F x := by ext i j; exact hp i j x
  rw [RingHom.map_det,he]

theorem PolyFn.on_open {S : Set U} {x : U} {q : U → ℂ} (h : PolyFn c q)
    (hx : x ∈ zClosure c S) (hne : q x ≠ 0) :
    x ∈ zClosure c {y | y ∈ S ∧ q y ≠ 0} := by
  obtain ⟨r,hr⟩ := h
  intro p hp
  exact Residual.zClosure_on_open (zClosure_iff.mp hx) p r (by rwa [hr])
    fun y hy hy' => hp y ⟨hy,by rwa [← hr]⟩

namespace Replica

def ConeMap (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (b : Bundle B)
    (M : Matrix A B ℂ) := InCone k Γ (a ⊙ₕ b.dual) (fun i => M i.1 i.2)

variable {M : Sq A}

theorem coneMap_of_has {N : Matrix A B ℂ} (h : HasMap k Γ a b N) :
    ConeMap k Γ a b N := actual h

theorem ConeMap.mul {C : Type} [Fintype B] {u : Bundle C} {P : Matrix A B ℂ}
    {Q : Matrix B C ℂ} (h : ConeMap k Γ a b P) (g : ConeMap k Γ b u Q) :
    ConeMap k Γ a u (P*Q) := by
      unfold ConeMap at *
      simp only [Matrix.mul_apply]
      exact InCone.join (a := a) (i := b) (b := u.dual) (k := k) (Γ := Γ)
        (v := fun i => P i.1 i.2) (w := fun i => Q i.1 i.2) h g

theorem ConeMap.scale {N : Matrix A B ℂ} (h : ConeMap k Γ a b N) (z : ℂ) :
    ConeMap k Γ a b (z • N) := InCone.scale h z

theorem ConeMap.matrix (h : ConeMap k Γ a a M) :
    M ∈ zClosure entries (insert 0 (Words.scales {N | Has k Γ a N})) := by
  intro p hp
  refine h p ?_
  rintro _ (rfl|⟨y,hy,z,rfl⟩)
  · exact hp 0 (Or.inl rfl)
  exact hp (z • square y) (Or.inr ⟨z,square y,hy,rfl⟩)

theorem ConeMap.from_matrix (h : M ∈ Words.cone {N | Has k Γ a N}) :
    ConeMap k Γ a a M := by
  intro p hp
  apply h
  rintro _ ⟨z,Y,hy,rfl⟩
  exact hp _ (Or.inr ⟨flat Y,hy,z,rfl⟩)

variable [Fintype A] [DecidableEq A]

theorem ConeMap.invertible (h : ConeMap k Γ a a M) (hu : IsUnit M) :
    M ∈ Words.cone (Words.drawnUnits k Γ a) := by
  have : Nonempty A := a.nonempty
  have hd : M.det ≠ 0 := (M.isUnit_iff_isUnit_det.mp hu).ne_zero
  have ht := PolyFn.on_open (PolyFn.det (F := id) (fun i j => PolyFn.var entries (i,j)))
    h.matrix hd
  refine zClosure_mono ?_ ht
  rintro _ ⟨rfl|⟨z,Y,hy,rfl⟩,hne⟩
  · exact (hne (det_zero (R := ℂ))).elim
  · change (z • Y).det ≠ 0 at hne
    rw [det_smul] at hne
    exact ⟨z,Y,⟨hy,Y.isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hne))⟩,rfl⟩

theorem ConeMap.admits (h : ConeMap k Γ a a M) (hu : IsUnit M) (ho : Over k M) :
    Admits k Γ a a M := Words.drawn_admits (h.invertible hu) ho

end Replica
end Holant

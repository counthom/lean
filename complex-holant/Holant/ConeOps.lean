import Holant.InvertibleCone

/-!
# Closure operations for converters and supported powers
-/

open Matrix
noncomputable section
namespace Holant
open Classical

variable {A B : Type} {Γ Δ : Menu} {k : Subfield ℂ} {a : Bundle A} {b : Bundle B}
  {M : Sq A} {T : Matrix A B ℂ} {U : Matrix B A ℂ}

theorem Over.inv [Fintype A] [DecidableEq A] (h : Over k M) (hu : IsUnit M) :
    Over k M⁻¹ := Residual.inverse_over_subfield h hu

theorem PowerPoint.project [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (hu : IsUnit (U*T)) : PowerPoint (T*U) (T*(U*T)⁻¹*U) := by
  apply PowerPoint.of_residual
  apply (Residual.compression_polynomial T U).map_zClosure (Residual.matrix_inverse_mem_powers hu)
  rintro _ ⟨n,rfl⟩
  apply Residual.subset_zClosure
  have he (m : ℕ) : (T*U)^(m+1) = T*(U*T)^m*U := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ _ (m+1),ih,pow_succ]
      simp only [Matrix.mul_assoc]
  exact ⟨n+1,he _⟩

theorem Admits.project [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (h : Admits k Γ a a (T*U)) (ht : Over k T) (hg : Over k U) (hu : IsUnit (U*T)) :
    Admits k Γ a a (T*((U*T)⁻¹*U)) := by
  rw [← Matrix.mul_assoc]
  exact h.power (PowerPoint.project hu) ((ht.mul ((hg.mul ht).inv hu)).mul hg)

namespace Replica

theorem InCone.keep {x : A → ℂ} (h : InCone k Γ a x) (e : Extends k Γ Δ) :
    InCone k Δ a x := by
  refine zClosure_mono ?_ h
  rintro _ (rfl|⟨y,hy,z,rfl⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨y,Draw.mono e.keep hy,z,rfl⟩

theorem ConeMap.keep (h : ConeMap k Γ a b T) (e : Extends k Γ Δ) :
    ConeMap k Δ a b T := InCone.keep h e

theorem ConeMap.reversed (h : ConeMap k Γ b a Tᴴ) :
    InCone k Γ (a ⊙ₕ b.dual).dual (fun i => star (T i.1 i.2)) := by
  rw [Bundle.dual_pair,Bundle.dual_dual]
  unfold ConeMap at h
  simp only [Matrix.conjTranspose_apply] at h
  have he := h.perm (.comm _ _)
  exact he

theorem ConeMap.adjoint (h : ConeMap k Γ a b T) (g : StableCones k Γ) :
    ConeMap k Γ b a Tᴴ := by
  unfold ConeMap at *
  simp only [Matrix.conjTranspose_apply]
  have hg := g h
  rw [Bundle.dual_pair,Bundle.dual_dual] at hg
  have he := hg.perm (.comm _ _)
  exact he

theorem ConeMap.pow [Fintype A] [DecidableEq A] (h : ConeMap k Γ a a M) (n : ℕ) :
    ConeMap k Γ a a (M^(n+1)) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ _ (n+1)]; exact ih.mul h

theorem ConeMap.power [Fintype A] [DecidableEq A] {N : Sq A} (h : ConeMap k Γ a a M)
    (hp : PowerPoint M N) : ConeMap k Γ a a N := by
  intro p h₀
  apply hp
  rintro _ ⟨n,rfl⟩
  exact h.pow n p h₀

theorem ConeMap.inverse [Fintype A] [DecidableEq A] (h : ConeMap k Γ a a M)
    (hu : IsUnit M) : ConeMap k Γ a a M⁻¹ := h.power (.matrixInverse hu)

end Replica
end Holant

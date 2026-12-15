import Holant.FullCuts

/-!
# From physical families with full cuts to simultaneous paired words

Fullness is required on the original words. No support or comparison
hypothesis is imposed on the minimum.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

theorem ReturnAt.annihilate {i : X} {j : (N i).I} {s : (edgeAt N i j).I} {M}
    (m : ReturnAt x i j s M) (L : Sq ((edgeAt N i j).V s))
    (h : ∀ t, L * (words x i).rows j s t = 0) : L * M = 0 := by
  cases m with
  | cut t M u =>
    have e : L * rowAt (row R N x i t) j = 0 := by
      by_cases r : row R N x i t ≠ 0
      · exact h ⟨⟨t,r⟩,rfl⟩
      rw [not_ne_iff.mp r]
      have ht : rowAt (0 : (∀ j, letter R N i t j) → ℂ) j = 0 := by ext; rfl
      rw [ht,Matrix.mul_zero]
    rw [← Matrix.mul_assoc]
    have he : L * (piece R N i t).row j (x ⟨i,t⟩) = 0 := by
      ext r z
      exact congrArg (fun Q => Q r ((tailPack (word R N i t) j).place.symm z)) e
    rw [he,Matrix.zero_mul]

theorem Returns.supported {i : X} {j : (N i).I} {s : (edgeAt N i j).I}
    (f : Returns x i j s) : IsUnit (∑ t, (words x i).rows j s t * ((words x i).rows j s t)ᴴ) := by
  apply supported_of_separation
  intro L h
  have he : ∀ M ∈ Submodule.span ℂ {M | ReturnAt x i j s M}, L * M = 0 := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem _ m => exact ReturnAt.annihilate m L h
    | zero => exact Matrix.mul_zero L
    | add _ _ _ _ u v => rw [Matrix.mul_add,u,v,add_zero]
    | smul z _ _ u => rw [Matrix.mul_smul,u,smul_zero]
  simpa only [Matrix.mul_one] using he (1 : Sq ((edgeAt N i j).V s)) f

theorem FullCuts.supported (f : FullCuts x) : Supported x :=
  fun i j s => (f i j s).supported

theorem Minimum.full (h : Minimum k k' Γ R N x y) (f : FullCuts x) : Supported y :=
  (f.transport h.orbit).supported

theorem Family.full_pairing [IsAlgClosed k] [ConjField k] (h : Family k Γ R N x)
    (hg : Γ.over k) (hq : NoQ k Γ) (f : FullCuts x) :
    ∃ y, Minimum k ⊤ Γ R N x y ∧ Supported y ∧ Paired y := by
  obtain ⟨y,r⟩ := h.minimum hg hq ⊤
  exact ⟨y,r,r.full f,r.paired (r.full f)⟩

end Holant.Layout.Network

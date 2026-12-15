import Holant.ReturnLift

/-! # Splicing at the cut and taking linear combinations -/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
open scoped Pointwise

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

variable {i : X} {j : (N i).I} {s : (edgeAt N i j).I} {M L : Sq ((edgeAt N i j).V s)}

def returnSpan (x : Data R N) (i : X) (j : (N i).I) (s : (edgeAt N i j).I) :=
  Submodule.span ℂ {M | ReturnAt x i j s M}

theorem row_draw (x : Data R N) (i : X) (t : (N i).label.ι) (j : (N i).I) :
    Draw ⊤ (catalogue x) (word R N i t j ⊙ₕ (tailPack (word R N i t) j).slots)
      (fun z => (piece R N i t).row j (x ⟨i,t⟩) z.1 z.2) := by
  have d : Draw ⊤ (catalogue x) (piece R N i t).slots (x ⟨i,t⟩) :=
    .named (mem_listed.mpr ⟨⟨i,t⟩,rfl⟩)
  obtain ⟨F,hF,e⟩ := source_replay d
  have g := ((piece R N i t).row_replay j hF).source
  rwa [e] at g

theorem ReturnAt.draw (h : ReturnAt x i j s M) : Has ⊤ (catalogue x) (wireAt N i j s) M := by
  cases h with
  | cut t P p =>
    have d : HasMap ⊤ (catalogue x) (word R N i t j) (tailPack (word R N i t) j).slots.dual
        ((piece R N i t).row j (x ⟨i,t⟩)) := by
      unfold HasMap
      rw [Bundle.dual_dual]
      exact row_draw x i t j
    exact d.mul p

theorem ReturnAt.mul (h : ReturnAt x i j s M) (l : ReturnAt x i j s L) :
    ReturnAt x i j s (M*L) := by
  cases h with
  | cut t P p =>
    rw [Matrix.mul_assoc]
    exact .cut t _ (p.mul l.draw)

theorem return_mul (h : M ∈ returnSpan x i j s) (g : L ∈ returnSpan x i j s) :
    M * L ∈ returnSpan x i j s := by
  have e : returnSpan x i j s * returnSpan x i j s ≤ returnSpan x i j s := by
    unfold returnSpan
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_,u,_,v,rfl⟩
    exact ReturnAt.mul u v
  exact e (Submodule.mul_mem_mul h g)

theorem Returns.of_unit (h : M ∈ returnSpan x i j s) (u : IsUnit M) : Returns x i j s := by
  let V := returnSpan x i j s
  let f : V →ₗ[ℂ] V := (LinearMap.mulLeft ℂ M).restrict (fun _ hv => return_mul h hv)
  have hi : Function.Injective f :=
    fun a b he => Subtype.ext (u.mul_left_cancel (congrArg Subtype.val he))
  obtain ⟨B,hB⟩ := LinearMap.injective_iff_surjective.mp hi ⟨M,h⟩
  have e : M * B.val = M := congrArg Subtype.val hB
  have t : B.val = 1 := u.mul_left_cancel (e.trans (Matrix.mul_one M).symm)
  change (1 : Sq _) ∈ V
  rw [← t]
  exact B.property

end Holant.Layout.Network

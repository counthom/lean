import Holant.ReturnGram

/-!
# Full returns are equivalent to collective support at the minimum

The individual witness at the source need not be the identity before
taking the limit. Its determinant suffices by closure under splicing.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

variable {i : X} {j : (N i).I} {s : (edgeAt N i j).I} {M L : Sq ((edgeAt N i j).V s)}

theorem lift_span {v : Values (catalogue x)} (h : Follows (Vertex.wire (vertices R N)) x y v)
    (m : M ∈ returnSpan y i j s) :
    ∃ B ∈ returnSpan x i j s, Carries (catalogue x) v (wireAt N i j s) B M := by
  induction m using Submodule.span_induction with
  | mem _ u =>
    obtain ⟨B,hB,g⟩ := ReturnAt.lift h u
    exact ⟨B,Submodule.subset_span hB,g⟩
  | zero => exact ⟨0,Submodule.zero_mem _,Carries.zero⟩
  | add _ _ _ _ f g =>
    obtain ⟨B,b,r⟩ := f
    obtain ⟨C,c,t⟩ := g
    exact ⟨_,Submodule.add_mem _ b c,r.add t⟩
  | smul z _ _ f =>
    obtain ⟨B,b,r⟩ := f
    exact ⟨_,Submodule.smul_mem _ z b,r.smul z⟩

theorem Returns.lift (m : Returns y i j s) (h : InOrbit (Vertex.wire (vertices R N)) x y) :
    Returns x i j s := by
  obtain ⟨v,hv⟩ := h.replay
  obtain ⟨B,hB,r⟩ := lift_span hv (show (1 : Sq _) ∈ returnSpan y i j s from m)
  refine Returns.of_unit hB ?_
  rw [Matrix.isUnit_iff_isUnit_det,← r.det hv.1,det_one]
  exact isUnit_one

theorem Minimum.returns_iff (h : Minimum k k' Γ R N x y) (i : X) (j : (N i).I)
    (s : (edgeAt N i j).I) : Returns x i j s ↔
      IsUnit (∑ t, (words y i).rows j s t * ((words y i).rows j s t)ᴴ) :=
  ⟨fun f => (f.transport h.orbit).supported,
    fun u => (returns_of_support h.catalogue u).lift h.orbit⟩

theorem Minimum.full_iff (h : Minimum k k' Γ R N x y) : FullCuts x ↔ Supported y :=
  ⟨h.full,fun u i j s => (h.returns_iff i j s).mpr (u i j s)⟩

end Holant.Layout.Network

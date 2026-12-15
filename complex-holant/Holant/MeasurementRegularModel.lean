import Holant.MeasurementRegularSlices
import Holant.MeasurementInput

/-!
# Transporting the adjoint back from the left representation

The slice theorem provides an orthogonal matrix model. Equality of
the represented ranges gives a linear equivalence, and preservation of
products makes it an algebra equivalence. In the corresponding simple
blocks the induced involution is ordinary conjugate transpose.
-/

namespace Holant.Measurement
open Matrix Classical
noncomputable section

variable {W I J : Type} [Fintype W] [DecidableEq W] [Fintype I] [Fintype J]
  {S : Subalgebra ℂ (Sq W)} {L : S →ₗ[ℂ] Sq I}

theorem model_equivalence (hi : Function.Injective L)
    (hm : ∀ X Y, L (X * Y) = L X * L Y)
    (d : Shape) {U : Matrix I d.right ℂ} (hu : Frame U)
    (hr : Set.range L = Set.range (d.represented U)) :
    ∃ e : S ≃ₐ[ℂ] d.RightAlgebra, ∀ X, d.represented U (e X) = L X := by
  let f := LinearEquiv.ofInjective L hi
  let g := LinearEquiv.ofInjective (d.represented U) (d.represented_injective hu)
  have he : LinearMap.range L = LinearMap.range (d.represented U) := SetLike.coe_injective hr
  let u := LinearEquiv.ofEq _ _ he
  let e := (f.trans u).trans g.symm
  have hh (X : S) : d.represented U (e X) = L X := by
    change (g (g.symm (u (f X)))).val = L X
    rw [g.apply_symm_apply]
    rfl
  have hmul (X Y : S) : e (X * Y) = e X * e Y := by
    apply d.represented_injective hu
    rw [hh, d.represented_mul hu, hh, hh, hm]
  have h1 : e 1 = 1 := by
    obtain ⟨X, hx⟩ := e.surjective 1
    have hu := hmul 1 X
    rw [one_mul, hx, mul_one] at hu
    exact hu.symm
  exact ⟨AlgEquiv.ofLinearEquiv e h1 hmul, hh⟩

theorem regular_model (hi : Function.Injective L)
    (hm : ∀ X Y, L (X * Y) = L X * L Y)
    {T : Matrix (J × I) I ℂ} (ht : Triangle T)
    (hr : Set.range L = Set.range (sliceOne T)) (he : (L 1).IsHermitian) :
    ∃ d : MatrixSystem S, ∀ X : S, L ⟨d.sharp X, d.sharp_mem X⟩ = (L X)ᴴ := by
  obtain ⟨e, he'⟩ : L 1 ∈ Set.range (sliceOne T) := by rw [← hr]; exact ⟨1, rfl⟩
  have hleft (x) : sliceOne T e * sliceOne T x = sliceOne T x := by
    obtain ⟨X, hx⟩ : sliceOne T x ∈ Set.range L := by rw [hr]; exact ⟨x, rfl⟩
    rw [he', ← hx, ← hm, one_mul]
  have hright (x) : sliceOne T x * sliceOne T e = sliceOne T x := by
    obtain ⟨X, hx⟩ : sliceOne T x ∈ Set.range L := by rw [hr]; exact ⟨x, rfl⟩
    rw [he', ← hx, ← hm, mul_one]
  obtain ⟨d, U, hu, hU⟩ := ht.slice_model e (he'.symm ▸ he) hleft hright
  obtain ⟨g, hg⟩ := model_equivalence hi hm d hu (hr.trans hU)
  let M : MatrixSystem S :=
    { X := d.X, D := d.S, ne := fun x => ⟨d.s₀ x⟩, alg := g }
  refine ⟨M, fun X => ?_⟩
  have hs : g ⟨M.sharp X, M.sharp_mem X⟩ = fun i => (g X i)ᴴ := funext (M.sharp_apply X)
  rw [← hg, ← hg X, hs, d.represented_adjoint]

end
end Holant.Measurement

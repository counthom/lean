import Holant.LegAlgebra

/-!
# An optimum already contains every later commuting idempotent

Restrict the trace pairing in the larger displayed algebra to tests
against the smaller one. Rank forces every trace functional to have
a representative in the smaller algebra. A commuting idempotent
equals its representative, even if the larger algebra has a radical.
-/

open Matrix Module
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ Δ : Menu} {A I : Type} {a : Bundle A} [Fintype A] [DecidableEq A]
  {k : Subfield ℂ} {S T : Subalgebra ℂ (Sq A)}

theorem Optimum.represent (h : Optimum k Γ a S) (e : Extends k Γ Δ)
    (d : Displayed k Δ a T) (s : S ≤ T) {X : Sq A} (x : X ∈ T) :
    ∃ Y ∈ S, ∀ Z ∈ T, (Y * Z).trace = (X * Z).trace := by
  let f := (Subalgebra.inclusion s).toLinearMap
  have hr : finrank ℂ S ≤ finrank ℂ ((pairing T).comp f).range := by
    rw [← faithful_rank h.faithful]
    apply rank_of_factor
    intro X hx
    ext Y
    exact DFunLike.congr_fun hx (f Y)
  have he : ((pairing T).comp f).range = (pairing T).range :=
    Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _)
      ((h.cap (.enlarge e) d).trans hr)
  have hx : pairing T ⟨X,x⟩ ∈ ((pairing T).comp f).range := by
    rw [he]
    exact LinearMap.mem_range_self _ _
  obtain ⟨Y,hy⟩ := hx
  exact ⟨Y.val,Y.property,fun Z hz => DFunLike.congr_fun hy (⟨Z,hz⟩ : T)⟩

theorem idem_overlap {X Y : Sq A} (x : X*X = X) (y : Y*Y = Y) (c : X*Y = Y*X)
    (e : (X*Y).trace = X.trace) : X*Y = X := by
  have l : X * (X*Y) = X*Y := by rw [← Matrix.mul_assoc,x]
  have r : X*Y*X = X*Y := by rw [Matrix.mul_assoc,← c,l]
  have b : X*Y*(X*Y) = X*Y := by rw [← Matrix.mul_assoc,r,Matrix.mul_assoc,y]
  symm
  apply sub_eq_zero.mp
  apply Residual.idempotent_eq_zero_of_trace_eq_zero
  · change (X-X*Y)*(X-X*Y) = _
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,x,l,r,b,sub_self,sub_zero]
  rw [trace_sub,e,sub_self]

theorem Optimum.commuting (h : Optimum k Γ a S) (e : Extends k Γ Δ)
    (d : Displayed k Δ a T) (s : S ≤ T) {X : Sq A} (x : X ∈ T)
    (i : X*X = X) (c : ∀ Z ∈ S, X*Z = Z*X) : X ∈ S := by
  obtain ⟨Y,hy,t⟩ := h.represent e d s x
  have yc := c Y hy
  have yi : Y*Y = Y := by
    apply sub_eq_zero.mp
    apply h.faithful _ (S.sub_mem (S.mul_mem hy hy) hy)
    intro Z hz
    rw [Matrix.sub_mul,trace_sub,Matrix.mul_assoc,t _ (T.mul_mem (s hy) (s hz)),
      ← Matrix.mul_assoc,yc,Matrix.mul_assoc,t _ (T.mul_mem x (s hz)),
      ← Matrix.mul_assoc,i,t Z (s hz),sub_self]
  have a : X*Y = X := idem_overlap i yi yc (by rw [yc,t X x,i])
  have b : Y*X = Y := idem_overlap yi i yc.symm (by rw [← yc,← t Y (s hy),yi])
  rw [← a,yc,b]
  exact hy

end Holant.Replica

import Holant.SpanOrbit

/-!
# A simultaneous orbit limit sends each physical cone into the new one

The extension of the linear map outside the old span is immaterial.
All cone points lie in the span. Continuity here means preservation
of polynomial closure by a linear map.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ Δ : Menu} {k : Subfield ℂ} {A B I : Type} {a : Bundle A} {b : Bundle B}
    {x y z u : A → ℂ} {v : Values Γ}

theorem InCone.span (h : InCone k Γ a x) : x ∈ Space k Γ a := by
  let := @Fintype.ofFinite _ a.finite
  by_contra hn
  obtain ⟨L,hl,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  have hp : PolyFn id L := PolyFn.linear (v := id) (fun i => PolyFn.var id i) L
  apply hl
  refine hp.zero h ?_
  rintro _ (rfl|⟨y,hy,c,rfl⟩)
  · exact map_zero _
  exact hk ((Space k Γ a).smul_mem _ (mem_space hy))

theorem InCone.mono (h : InCone k Γ a x) (t : Γ ⊆ Δ) : InCone k Δ a x := by
  refine zClosure_mono ?_ h
  rintro _ (rfl|⟨y,hy,c,rfl⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨y,Draw.mono t hy,c,rfl⟩

theorem CarriesTensor.cone (t : CarriesTensor Γ v a x y) (hv : inOrbitClosure Γ v)
    (h : InCone k Γ a x) : InCone k (changed Γ v) a y := by
  let := @Fintype.ofFinite _ a.finite
  obtain ⟨L,g⟩ := CarriesTensor.linear hv k a
  rw [t.unique (g x h.span) hv]
  refine Cone.map (F := L) (S := {u | Draw k Γ a u}) (T := {u | Draw k (changed Γ v) a u}) h (fun i => PolyFn.linear (v := id) (fun j => PolyFn.var id j)
    ((LinearMap.proj i).comp L)) (map_zero L) (fun _ _ => map_smul _ _ _) ?_
  intro u hu
  obtain ⟨r,e,d⟩ := CarriesTensor.of_draw (show Draw k Γ a u from hu) v
  rw [(g u (mem_space hu)).unique e hv]
  exact actual d

theorem InCone.transport (h : InCone k Γ a x) (hv : inOrbitClosure Γ v) (t : changed Γ v ⊆ Δ) :
    ∃ y, CarriesTensor Γ v a x y ∧ InCone k Δ a y := by
  obtain ⟨y,g⟩ := CarriesTensor.of_span h.span v
  exact ⟨y,g,(g.cone hv h).mono t⟩

end Holant.Replica

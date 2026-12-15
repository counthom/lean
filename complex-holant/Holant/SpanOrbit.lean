import Holant.InitialProgram

/-!
# Transport on the diagram span

Polynomial covariance at the orbit determines a unique value at a
specified limit. Linearity holds on the whole diagram span, regardless
of which expression for an element in the span is used.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ Δ : Menu} {k : Subfield ℂ} {A B I : Type} {a : Bundle A} {b : Bundle B}
    {x y z u : A → ℂ} {v : Values Γ}

def CarriesTensor (Γ : Menu) (v : Values Γ) (a : Bundle A) (x y : A → ℂ) : Prop :=
  ∃ F : Values Γ → A → ℂ, (∀ i, PolyFn (coords Γ) (fun w => F w i)) ∧ F v = y ∧
    ∀ g, F (moved Γ g) = g.run a x

namespace CarriesTensor

theorem unique (h : CarriesTensor Γ v a x y) (d : CarriesTensor Γ v a x z)
    (hv : inOrbitClosure Γ v) : y = z := by
  obtain ⟨F,f,rfl,r⟩ := h
  obtain ⟨H,j,rfl,t⟩ := d
  funext i
  apply (f i).equal (j i) hv
  rintro _ ⟨g,rfl⟩
  exact congrFun ((r g).trans (t g).symm) i

theorem of_draw (h : Draw k Γ a x) (v : Values Γ) :
    ∃ y, CarriesTensor Γ v a x y ∧ Draw k (changed Γ v) a y := by
  obtain ⟨F,t,rfl⟩ := source_replay h
  exact ⟨_,⟨F,t.poly,rfl,t.equiv⟩,t.draw v⟩

theorem zero : CarriesTensor Γ v a 0 0 := by
  let := @Fintype.ofFinite _ a.finite
  exact ⟨fun _ => 0,fun _ => .const _ _,rfl,fun _ => by rw [Change.run_eq,mulVec_zero]⟩

theorem add (h : CarriesTensor Γ v a x y) (g : CarriesTensor Γ v a z u) :
    CarriesTensor Γ v a (x+z) (y+u) := by
  let := @Fintype.ofFinite _ a.finite
  obtain ⟨F,f,rfl,r⟩ := h
  obtain ⟨G,j,rfl,t⟩ := g
  refine ⟨fun w => F w + G w,fun i => (f i).add (j i),rfl,fun s => ?_⟩
  dsimp only
  rw [r,t,Change.run_eq,Change.run_eq,Change.run_eq,mulVec_add]

theorem smul (h : CarriesTensor Γ v a x y) (c : ℂ) :
    CarriesTensor Γ v a (c • x) (c • y) := by
  let := @Fintype.ofFinite _ a.finite
  obtain ⟨F,f,rfl,r⟩ := h
  refine ⟨fun w => c • F w,fun i => (PolyFn.const _ c).mul (f i),rfl,fun s => ?_⟩
  dsimp only
  rw [r,Change.run_eq,Change.run_eq,mulVec_smul]

theorem of_span (h : x ∈ Space k Γ a) (v : Values Γ) :
    ∃ y, CarriesTensor Γ v a x y := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y,g,_⟩ := of_draw h v
    exact ⟨y,g⟩
  | zero => exact ⟨_,zero⟩
  | add _ _ _ _ ih ig => exact ⟨_,ih.choose_spec.add ig.choose_spec⟩
  | smul c _ _ ih => exact ⟨_,ih.choose_spec.smul c⟩

theorem linear (hv : inOrbitClosure Γ v) (k : Subfield ℂ) (a : Bundle A) :
    ∃ L : (A → ℂ) →ₗ[ℂ] (A → ℂ), ∀ x ∈ Space k Γ a, CarriesTensor Γ v a x (L x) := by
  let H := Space k Γ a
  choose f h using fun x : H => of_span x.property v
  let M : H →ₗ[ℂ] (A → ℂ) := {
    toFun := f
    map_add' := fun x z => (h (x+z)).unique ((h x).add (h z)) hv
    map_smul' := fun c x => (h (c • x)).unique ((h x).smul c) hv }
  obtain ⟨j,hj⟩ := LinearMap.exists_leftInverse_of_injective H.subtype
    (LinearMap.ker_eq_bot.mpr H.injective_subtype)
  refine ⟨M.comp j,fun x hx => ?_⟩
  have e : j x = (⟨x,hx⟩ : H) := LinearMap.congr_fun hj ⟨x,hx⟩
  rw [LinearMap.comp_apply,e]
  exact h _

end CarriesTensor
end Holant.Replica

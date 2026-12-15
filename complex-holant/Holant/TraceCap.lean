import Holant.Displayed

/-!
# Maximizing trace rank through finite extensions

Maximize the dimension of a displayed algebra with faithful trace.
Every displayed algebra has a trace-preserving image with faithful
trace, giving the required bound even on subspaces of the source.
-/

open Matrix Module
noncomputable section
namespace Holant.Replica
open Classical Measurement

variable {Γ Δ Λ : Menu} {A I : Type} {a : Bundle A} [Fintype A]
  [DecidableEq A] {k : Subfield ℂ} {S T : Subalgebra ℂ (Sq A)}

def pairing (S : Subalgebra ℂ (Sq A)) : S →ₗ[ℂ] Module.Dual ℂ S :=
  LinearMap.mk₂ ℂ (fun X Y : S => (X.val * Y.val).trace)
    (by intros; simp only [Subalgebra.coe_add,Matrix.add_mul,trace_add])
    (by intros; simp only [Subalgebra.coe_smul,Matrix.smul_mul,trace_smul,smul_eq_mul])
    (by intros; simp only [Subalgebra.coe_add,Matrix.mul_add,trace_add])
    (by intros; simp only [Subalgebra.coe_smul,Matrix.mul_smul,trace_smul,smul_eq_mul])

theorem rank_of_factor {U W Z : Type} [AddCommGroup U] [AddCommGroup W] [AddCommGroup Z]
    [Module ℂ U] [Module ℂ W] [Module ℂ Z] [Module.Finite ℂ U]
    (p : U →ₗ[ℂ] W) (f : U →ₗ[ℂ] Z) (h : ∀ x, f x = 0 → p x = 0) :
    finrank ℂ p.range ≤ finrank ℂ f.range := by
  have he : f.ker ≤ p.ker := fun x hx => h x hx
  have ht := Submodule.finrank_mono he
  have hp := p.finrank_range_add_finrank_ker
  have hf := f.finrank_range_add_finrank_ker
  omega

theorem faithful_rank (h : TraceFaithful S) : finrank ℂ (pairing S).range = finrank ℂ S := by
  apply LinearMap.finrank_range_of_inj
  intro X Y hxy
  apply sub_eq_zero.mp
  have hx : pairing S (X-Y) = 0 := by rw [map_sub,hxy,sub_self]
  apply Subtype.ext
  apply h _ (X-Y).property
  intro Y hy
  exact DFunLike.congr_fun hx (⟨Y,hy⟩ : S)

theorem rank_via_image {φ : S →ₐ[ℂ] Sq A} (tr : ∀ X : S, (φ X).trace = X.val.trace) :
    finrank ℂ (pairing S).range ≤ finrank ℂ φ.range := by
  change _ ≤ finrank ℂ φ.toLinearMap.range
  apply rank_of_factor
  intro X hx
  ext Y
  change (X*Y).val.trace = 0
  change φ X = 0 at hx
  rw [← tr,map_mul,hx,Matrix.zero_mul,trace_zero]

/-- A monotone bound over all subsequent compatible finite passages. -/
def Cap (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (n : ℕ) :=
  ∀ {Δ S}, Passage k Γ Δ → Displayed k Δ a S → finrank ℂ (pairing S).range ≤ n

theorem Cap.later {n : ℕ} (h : Cap k Γ a n) (e : Passage k Γ Δ) : Cap k Δ a n :=
  fun f => h (e.trans f)

theorem Cap.subspace {n : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (h : Cap k Γ a n) (e : Passage k Γ Δ) (s : Displayed k Δ a S)
    (p : U →ₗ[ℂ] Module.Dual ℂ U) (f : U →ₗ[ℂ] S)
    (ht : ∀ X Y, p X Y = ((f X).val * (f Y).val).trace) :
    finrank ℂ p.range ≤ n := by
  have he : finrank ℂ p.range ≤ finrank ℂ ((pairing S).comp f).range := by
    apply rank_of_factor
    intro X hx
    ext Y
    rw [ht]
    exact DFunLike.congr_fun hx (f Y)
  exact he.trans ((Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans (h e s))

variable [IsAlgClosed k] [ConjField k]

theorem Displayed.reduce (s : Displayed k Γ a S) (hg : Γ.over k) (hq : NoQ k Γ) :
    ∃ (Δ : Menu) (φ : S →ₐ[ℂ] Sq A), Passage k Γ Δ ∧ Displayed k Δ a φ.range ∧
      TraceFaithful φ.range ∧ (∀ X : S, (φ X).trace = X.val.trace) := by
  obtain ⟨I,f,i,F,hi,hf,h⟩ := s
  obtain ⟨Δ,j,G,φ,e,ha,he,w,hφ,tr,_⟩ := reduce_algebra hg hq hi hf h
  exact ⟨Δ,φ,e,⟨I,f,j,G,ha,he,w⟩,hφ,tr⟩

theorem maximum (hg : Γ.over k) (hq : NoQ k Γ) (h : Has k Γ a 1) :
    ∃ (Δ : Menu) (S : Subalgebra ℂ (Sq A)), Passage k Γ Δ ∧
      Displayed k Δ a S ∧ TraceFaithful S ∧ Cap k Δ a (finrank ℂ S) := by
  let P (S : Subalgebra ℂ (Sq A)) :=
    ∃ Δ, Passage k Γ Δ ∧ Displayed k Δ a S ∧ TraceFaithful S
  have hn : ∃ S, P S := by
    obtain ⟨S,hs⟩ := displayed_nonempty h
    obtain ⟨Δ,φ,e,u,t,_⟩ := hs.reduce hg hq
    exact ⟨_,Δ,e,u,t⟩
  obtain ⟨S,⟨Δ,e,s,t⟩,hm⟩ := greatest_dimension hn
  refine ⟨Δ,S,e,s,t,?_⟩
  intro Λ T f w
  have r := e.trans f
  obtain ⟨Ω,φ,g,u,d,tr⟩ := w.reduce r.reach.over (hq.later r.reach)
  exact (rank_via_image tr).trans (hm _ ⟨Ω,r.trans g,u,d⟩)

end Holant.Replica

import Holant.LayerCut

/-!
# Transporting nonunital spaces of supported operators
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Replica Measurement

variable {Γ Δ Ω : Menu} {v : Values Γ} {A B I : Type} {a : Bundle A} {b : Bundle B}
  [Fintype A] [Fintype B] {k : Subfield ℂ}
  {H K : Submodule ℂ (Sq A)} {P Q : Sq A}

theorem Replica.Carries.kron {U V : Sq B} (h : Carries Γ v a P Q) (g : Carries Γ v b U V) :
    Carries Γ v (a ⊙ₕ b) (P ⊗ₖ U) (Q ⊗ₖ V) := by
  obtain ⟨F,hF,rfl,e⟩ := h
  obtain ⟨G,hG,rfl,t⟩ := g
  refine ⟨_,hF.kron hG,rfl,fun s => ?_⟩
  rw [e,t,Bundle.dual_pair,Change.matrix,Change.matrix,← kroneckerMap_transpose,
    ← mul_kronecker_mul,← mul_kronecker_mul]

theorem Replica.Carries.total [Fintype I] {F G : I → Sq A}
    (h : ∀ i, Carries Γ v a (F i) (G i)) :
    Carries Γ v a (∑ i, F i) (∑ i, G i) := by
  generalize (Finset.univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

namespace Tower

structure Transfer (Γ : Menu) (v : Values Γ) (a : Bundle A)
    (H K : Submodule ℂ (Sq A)) : Prop where
  forward : ∀ X ∈ H, ∃ Y ∈ K, Carries Γ v a X Y
  backward : ∀ Y ∈ K, ∃ X ∈ H, Carries Γ v a X Y

theorem Transfer.span {F G : I → Sq A} (h : ∀ i, Carries Γ v a (F i) (G i)) :
    Transfer Γ v a (Submodule.span ℂ (Set.range F)) (Submodule.span ℂ (Set.range G)) := by
  refine ⟨fun _ => Carries.span h,?_⟩
  intro Y hy
  induction hy using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨i,rfl⟩ := hw
    exact ⟨_,Submodule.subset_span (Set.mem_range_self _),h i⟩
  | zero => exact ⟨0,Submodule.zero_mem _,.zero⟩
  | add _ _ _ _ h g =>
    obtain ⟨X,hx,he⟩ := h
    obtain ⟨Y,hy,hf⟩ := g
    exact ⟨_,Submodule.add_mem _ hx hy,he.add hf⟩
  | smul z _ _ ih =>
    obtain ⟨X,hx,he⟩ := ih
    exact ⟨_,Submodule.smul_mem _ z hx,he.smul z⟩

theorem Transfer.mem (t : Transfer Γ v a H K) (hv : inOrbitClosure Γ v)
    (x : Carries Γ v a P Q) (hx : P ∈ H) : Q ∈ K := by
  obtain ⟨Y,hY,e⟩ := t.forward P hx
  rwa [e.unique x hv] at hY

theorem Transfer.supported (t : Transfer Γ v a H K) (hv : inOrbitClosure Γ v)
    (p : Carries Γ v a P Q) (h : Supported P H) : Supported Q K := by
  refine ⟨t.mem hv p h.mem,?_,?_⟩
  · intro Y hy
    obtain ⟨X,hx,e⟩ := t.backward Y hy
    have hh := p.mul e
    rw [h.left X hx] at hh
    exact hh.unique e hv
  intro Y hy
  obtain ⟨X,hx,e⟩ := t.backward Y hy
  have hh := e.mul p
  rw [h.right X hx] at hh
  exact hh.unique e hv

theorem Transfer.mult (t : Transfer Γ v a H K) (hv : inOrbitClosure Γ v)
    (m : Multiplicative H) : Multiplicative K := by
  intro Y hy Z hz
  obtain ⟨X,hx,e⟩ := t.backward Y hy
  obtain ⟨W,hw,g⟩ := t.backward Z hz
  exact t.mem hv (e.mul g) (m X hx W hw)

theorem Family.restore (h : Family k Γ a H) (hg : Γ.over k) (hv : inOrbitClosure Γ v)
    (ho : (changed Γ v).over k) (u : changed Γ v ⊆ Ω) (hΩ : Ω.over k) :
    ∃ (Δ : Menu) (K : Submodule ℂ (Sq A)), Extends k Ω Δ ∧ Family k Δ a K ∧
      Transfer Γ v a H K ∧ K ≤ operators k (changed Γ v) a := by
  obtain ⟨I,f,i,F,hi,hf,rfl⟩ := h
  obtain ⟨Δ,j,e,r⟩ := restore_from hi hv ho u hΩ
  obtain ⟨G,w,t,g⟩ := r.exposed hv hg hi hf
  refine ⟨Δ,_,e,⟨I,f,j,G,r.alphabet hv hi,w,rfl⟩,.span t,Submodule.span_le.mpr ?_⟩
  rintro _ ⟨l,rfl⟩
  exact op_mem (g l)

theorem Family.reduce (h : Family k Γ a H) (hg : Γ.over k) (hv : inOrbitClosure Γ v)
    (ho : (changed Γ v).over k) (u : Extends k (changed Γ v) Ω) :
    ∃ (Δ : Menu) (K : Submodule ℂ (Sq A)), Extends k Ω Δ ∧ Family k Δ a K ∧
      Transfer Γ v a H K ∧ K ≤ operators k (changed Γ v) a :=
  h.restore hg hv ho u.keep u.over

def form (H : Submodule ℂ (Sq A)) : H →ₗ[ℂ] Module.Dual ℂ H :=
  LinearMap.mk₂ ℂ (fun X Y : H => (X.val * Y.val).trace)
    (by intros; simp only [Submodule.coe_add,Matrix.add_mul,trace_add])
    (by intros; simp only [Submodule.coe_smul_of_tower,Matrix.smul_mul,trace_smul,smul_eq_mul])
    (by intros; simp only [Submodule.coe_add,Matrix.mul_add,trace_add])
    (by intros; simp only [Submodule.coe_smul_of_tower,Matrix.mul_smul,trace_smul,smul_eq_mul])

theorem Transfer.linear (t : Transfer Γ v a H K) (hv : inOrbitClosure Γ v) :
    ∃ f : H →ₗ[ℂ] K, Function.Surjective f ∧ ∀ X : H, Carries Γ v a X.val (f X).val := by
  have hh (X : H) : ∃ Y : K, Carries Γ v a X.val Y.val := by
    obtain ⟨Y,hy,e⟩ := t.forward X X.property
    exact ⟨⟨Y,hy⟩,e⟩
  choose f hf using hh
  let L : H →ₗ[ℂ] K := {
    toFun := f
    map_add' := fun X Y => Subtype.ext ((hf (X+Y)).unique ((hf X).add (hf Y)) hv)
    map_smul' := fun z X => Subtype.ext ((hf (z • X)).unique ((hf X).smul z) hv) }
  refine ⟨L,?_,hf⟩
  intro Y
  obtain ⟨X,hx,e⟩ := t.backward Y Y.property
  exact ⟨⟨X,hx⟩,Subtype.ext ((hf _).unique e hv)⟩

variable [DecidableEq A]

theorem Transfer.rank (t : Transfer Γ v a H K) (hv : inOrbitClosure Γ v) :
    finrank ℂ (form H).range ≤ finrank ℂ K := by
  obtain ⟨f,_,hf⟩ := t.linear hv
  apply le_trans _ (Submodule.finrank_le f.range)
  apply rank_of_factor
  intro X hx
  ext Y
  have he := ((hf X).mul (hf Y)).trace hv
  rw [hx,Submodule.coe_zero,Matrix.zero_mul,trace_zero] at he
  exact he.symm

theorem Transfer.rank_eq (t : Transfer Γ v a H K) (hv : inOrbitClosure Γ v)
    (hk : Sound K) : finrank ℂ (form H).range = finrank ℂ K := by
  obtain ⟨f,hs,hf⟩ := t.linear hv
  refine le_antisymm (t.rank hv) ?_
  have he : finrank ℂ f.range = finrank ℂ K := by rw [LinearMap.range_eq_top.mpr hs,finrank_top]
  rw [← he]
  apply rank_of_factor
  intro X hx
  apply Subtype.ext
  apply hk _ (f X).property
  intro Y hy
  obtain ⟨W,hw⟩ := hs (⟨Y,hy⟩ : K)
  rw [← show (f W).val = Y from congrArg Subtype.val hw]
  rw [((hf X).mul (hf W)).trace hv]
  exact DFunLike.congr_fun hx W

end Tower
end Holant

import Holant.NormalizedControls

/-!
# The rank input of the reversed-pair test

The normalized family is an actual marked family after adjoining
supported inverses. The sector algebra embeds with its trace pairing
in a multiplicatively closed marked space. This discharges the
trace-rank hypothesis on the two residual levels.
-/

open Matrix Module
noncomputable section
namespace Holant.Tower
open Classical Measurement Reversed Residual Replica

variable {Γ Δ : Menu} {A I B D : Type} {V : I → Type} [Fintype A] [∀ t, Fintype (V t)]
  [∀ t, DecidableEq (V t)] {c : Cuts A V} {P : I → Sq A}
  {a : Bundle A} {i : Bundle I} {d : Bundle D} {b : Bundle B} {k : Subfield ℂ}
  [Fintype I] [DecidableEq I] [Fintype B] [Fintype D]
  {K : Submodule ℂ (Sq A)}

omit [Fintype I] in
theorem CutBasis.selected (e : CutBasis P c) (t j : I) (M : Sq (V j)) :
    P t * insertBlock c j M = if t = j then insertBlock c j M else 0 := by
  by_cases h : t = j
  · subst t
    rw [← e.unit,e.mul,Matrix.one_mul,ite_eq_left rfl]
  rw [← e.unit,e.other h,ite_eq_right h]

omit [Fintype I] in
theorem CutBasis.selected_right (e : CutBasis P c) (t j : I) (M : Sq (V j)) :
    insertBlock c j M * P t = if t = j then insertBlock c j M else 0 := by
  by_cases h : t = j
  · subst t
    rw [← e.unit,e.mul,Matrix.mul_one,ite_eq_left rfl]
  rw [← e.unit,e.other (Ne.symm h),ite_eq_right h]

theorem CutBasis.mark (e : CutBasis P c) {T : D → Blocks V} (hi : Alphabet k Γ i)
    (hd : Alphabet k Γ d) (ht : Exposed k Γ (i ⊙ₕ d) a (tagged c T))
    {σ : B → D} (hu : ∑ j, T (σ j) = 1) :
    Marked k Γ a P (Submodule.span ℂ (Set.range (tagged c T))) := by
  let H := Submodule.span ℂ (Set.range (tagged c T))
  have p (t : I) : P t ∈ H := by
    have hh := congrFun hu t
    rw [Finset.sum_apply,Pi.one_apply] at hh
    rw [← e.unit,← hh,map_sum]
    exact H.sum_mem fun j _ => Submodule.subset_span (Set.mem_range_self (t,σ j))
  have hs : Supported (∑ t, P t) H := by
    refine Supported.of_span (H.sum_mem fun j _ => p j) ?_ ?_
    · rintro ⟨j,l⟩
      simp [Matrix.sum_mul,tagged,e.selected]
    rintro ⟨j,l⟩
    simp [Matrix.mul_sum,tagged,e.selected_right]
  refine ⟨⟨hs,I × D,inferInstance,i ⊙ₕ d,_,hi.pair hd,ht,rfl⟩,p,?_⟩
  intro t X hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨⟨j,l⟩,rfl⟩ := hy
    rw [tagged,e.selected,e.selected_right]
  | zero => simp
  | add _ _ _ _ f g => rw [Matrix.mul_add,Matrix.add_mul,f,g]
  | smul z _ _ f => rw [Matrix.mul_smul,Matrix.smul_mul,f]

omit [Fintype D] in
theorem CutBasis.includes (e : CutBasis P c) {T : D → Blocks V}
    (h : Submodule.span ℂ (Set.range (tagged c T)) ≤ K) (m : Marked k Γ a P K)
    (u : Multiplicative K) (X : Blocks V) (hx : X ∈ sectorAlgebra T) : assemble c X ∈ K := by
  unfold sectorAlgebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem X he =>
    rcases he with ⟨j,rfl⟩|⟨t,rfl⟩
    · exact K.sum_mem fun t _ => h (Submodule.subset_span (Set.mem_range_self (t,j)))
    rw [e.assemble_sector]
    exact m.has t
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,e.assemble_one]
    exact K.smul_mem z m.mem
  | add _ _ _ _ g f => rw [map_add]; exact K.add_mem g f
  | mul _ _ _ _ g f => rw [e.assemble_mul]; exact u _ g _ f

omit [Fintype D] in
theorem CutBasis.rank (e : CutBasis P c) {T : D → Blocks V}
    (h : Submodule.span ℂ (Set.range (tagged c T)) ≤ K) (m : Marked k Γ a P K)
    (u : Multiplicative K) {n : ℕ} (hn : finrank ℂ (form K).range ≤ n) :
    finrank ℂ (traceForm (sectorAlgebra T)).range ≤ n := by
  let f : sectorAlgebra T →ₗ[ℂ] K :=
    ((assemble c).comp (sectorAlgebra T).val.toLinearMap).codRestrict K
      (fun X => e.includes h m u _ X.property)
  apply trace_bound hn _ f
  intro X Y
  change (∑ t, (X.val t * Y.val t).trace) = (assemble c X.val * assemble c Y.val).trace
  rw [← e.assemble_mul,e.assemble_trace]
  rfl

variable [DecidableEq A]

theorem RankLimit.bound [DecidableEq B] {n : ℕ} (h : RankLimit k Γ a P n) (hn : n ≤ Fintype.card I)
    (p : Shown k Γ a P) (e : CutBasis P c) : Bound k Γ a c B := by
  intro Δ b F G t hb hf hg hu
  obtain ⟨i,hi,ht⟩ := p.keep t
  have g := hi.copies t.over
  have w := hb.copies t.over
  obtain ⟨Λ,r,z⟩ := e.normalized ht g w (e.raw ht g w hf hg) hu
  have hm := e.mark (hi.keep r) ((hb.pair hb).keep r) z hu.normalized_sum
  obtain ⟨K,u,m,f,s⟩ := h.enclose (t.trans r) hm
  exact (e.rank u m f s).trans hn

end Holant.Tower

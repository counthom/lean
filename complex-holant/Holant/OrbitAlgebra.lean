import Holant.OrbitFamily

/-!
# The image algebra at a reduction

A spanning family transports by an algebra homomorphism in the given
representation. It preserves the trace of every element and hence the
bilinear pairing. Its image is spanned by the replayed family.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Replica Measurement

variable {Γ : Menu} {v : Values Γ} {A I : Type} {a : Bundle A} [Fintype A]
  [DecidableEq A] {k : Subfield ℂ} {F G : I → Sq A} {S : Subalgebra ℂ (Sq A)}

theorem Spans.normal (h : Spans F S) : Normalized F := by
  rw [Normalized,h]
  exact S.one_mem

theorem Spans.generated (h : Spans F S) : Algebra.adjoin ℂ (Set.range F) = S := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact h.mem i
  have he : S.toSubmodule ≤ (Algebra.adjoin ℂ (Set.range F)).toSubmodule := by
    rw [← h]
    exact Submodule.span_le.mpr (fun _ hx => Algebra.subset_adjoin hx)
  exact fun _ hx => he hx

namespace Replica

/-- Only enlargements retaining all earlier names and simultaneous reductions
are used when selecting the maximal trace rank. -/
inductive Passage (k : Subfield ℂ) : Menu → Menu → Prop
  | enlarge {Γ Δ : Menu} (e : Extends k Γ Δ) : Passage k Γ Δ
  | reduce {Γ : Menu} (hg : Γ.over k) (v : Values Γ) (hv : inOrbitClosure Γ v)
      (ho : (changed Γ v).over k) (hb : BalancedList (changed Γ v)) :
      Passage k Γ (changed Γ v)
  | trans {Γ Λ Δ : Menu} : Passage k Γ Λ → Passage k Λ Δ → Passage k Γ Δ

theorem Passage.reach {Δ : Menu} (e : Passage k Γ Δ) : Reach k Γ Δ := by
  induction e with
  | enlarge e => exact e.reach
  | reduce hg v hv ho => exact (Reach.start hg).next (.coordinates v hv) ho
  | trans _ _ h g => exact h.trans g

theorem Carries.hom (h : ∀ i, Carries Γ v a (F i) (G i)) (hv : inOrbitClosure Γ v)
    (s : Spans F S) :
    ∃ φ : S →ₐ[ℂ] Sq A, (∀ X : S, Carries Γ v a X.val (φ X)) ∧ Spans G φ.range ∧
      (∀ X : S, (φ X).trace = X.val.trace) := by
  have hm (X : S) : ∃ Y ∈ Submodule.span ℂ (Set.range G), Carries Γ v a X.val Y := by
    apply Carries.span h
    rw [s]
    exact X.property
  choose f hf e using hm
  let φ : S →ₐ[ℂ] Sq A := {
    toFun := f
    map_zero' := (e 0).unique .zero hv
    map_one' := (e 1).unique .one hv
    map_add' := fun X Y => (e (X+Y)).unique ((e X).add (e Y)) hv
    map_mul' := fun X Y => (e (X*Y)).unique ((e X).mul (e Y)) hv
    commutes' := fun z => by
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
      exact (e (z • 1)).unique (Carries.one.smul z) hv }
  refine ⟨φ,e,le_antisymm ?_ ?_,fun X => (e X).trace hv⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨F i,s.mem i⟩,(e _).unique (h i) hv⟩
  rintro _ ⟨x,rfl⟩
  exact hf x

theorem injective_of_faithful (hs : TraceFaithful S) {φ : S →ₐ[ℂ] Sq A}
    (h : ∀ X : S, (φ X).trace = X.val.trace) : Function.Injective φ := by
  intro X Y e
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply hs _ (X-Y).property
  intro M hm
  change ((X-Y : S) * (⟨M,hm⟩ : S)).val.trace = 0
  rw [← h,map_mul,map_sub,e,sub_self,Matrix.zero_mul,trace_zero]

variable [Fintype I] [DecidableEq I] [IsAlgClosed k] [ConjField k] {i : Bundle I}

theorem reduce_algebra (hg : Γ.over k) (hq : NoQ k Γ) (hi : Alphabet k Γ i)
    (hf : Exposed k Γ i a F) (s : Spans F S) :
    ∃ (Δ : Menu) (j : Bundle I) (G : I → Sq A) (φ : S →ₐ[ℂ] Sq A),
      Passage k Γ Δ ∧ Alphabet k Δ j ∧ Exposed k Δ j a G ∧ Spans G φ.range ∧
      TraceFaithful φ.range ∧ (∀ X : S, (φ X).trace = X.val.trace) ∧
      ∀ l, φ ⟨F l,s.mem l⟩ = G l := by
  obtain ⟨v,Δ,j,G,hv,hb,_,r,e,ha,he,hc,hn,ht⟩ := reduce_family hg hi hf s.normal
  obtain ⟨φ,hφ,u,tr⟩ := Carries.hom hc hv s
  have hs := (he.algebra e.over ha (hq.later e) hn ht).1
  rw [u.generated] at hs
  exact ⟨Δ,j,G,φ,.trans (.reduce hg v hv (show (changed Γ v).over k from
    fun t ht => e.over _ (r.keep ht)) hb) (.enlarge r),ha,he,u,hs,tr,fun l => (hφ _).unique (hc l) hv⟩

end Replica
end Holant

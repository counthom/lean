import Holant.CommonSectors

/-!
# Scalar individual legs force both dimension bounds

If the leg algebra is scalar in each sector, the partial trace
is injective on the entire two-copy space. Indeed a zero partial trace
annihilates every sector test, hence the range of the realigned unit.
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A I : Type} {a : Bundle A} [Fintype A] [DecidableEq A] [Fintype I]
  {k : Subfield ℂ} {P : I → Sq A} {S B : Subalgebra ℂ (Sq A)}
  {H : Submodule ℂ (Sq (A × A))} {L : Submodule ℂ (Sq (A × A × A))} {U : Super A A}

omit [Fintype I] in
theorem SameSectors.small {d : MatrixSystem B} (h : SameSectors P d.central)
    (u : ∀ x, Fintype.card (d.parts.U x) ≤ 1) :
    B.toSubmodule ≤ Submodule.span ℂ (Set.range P) := by
  intro X hx
  rw [d.expand X hx]
  apply Submodule.sum_mem
  intro x _
  have sub : Subsingleton (d.D x) := Fintype.card_le_one_iff_subsingleton.mp (u x)
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  obtain ⟨t,ht⟩ := h.backward x
  have he : d.central x = d.E x i i := by
    rw [d.central_eq,Fintype.sum_eq_single i]
    intro l hl
    exact (hl (sub.elim _ _)).elim
  rw [sub.elim j i,← he,ht]
  exact Submodule.subset_span (Set.mem_range_self t)

theorem ThreeLevels.kill_sectors (h : ThreeLevels k Ω Γ a S P H L)
    {X} (hx : X ∈ H) (ht : traceLast X = 0) (Y) (hy : Y ∈ Submodule.span ℂ (Set.range P)) :
    act (spread X) Y = 0 := by
  induction hy using Submodule.span_induction with
  | zero => exact act_zero _
  | add _ _ _ _ u v => rw [act_add,u,v,add_zero]
  | smul z _ _ u => rw [act_smul,u,smul_zero]
  | mem _ he =>
    obtain ⟨i,rfl⟩ := he
    have d := (InBlocks.spread_iff X).mp (h.two.blocks' hx)
    have e := congrArg (fun T => act T 1) (d.inter h.one.sep.through h.one.sep.through i)
    have a1 : act (spread X) 1 = 0 := (uncouple_one X).trans ht
    simp only [act_mul,a1,act_zero,through,act_kron,transpose_transpose,Matrix.mul_one,
      h.one.sep.idem] at e
    exact e.symm

theorem Legs.trace_injective (v : Legs k Γ a S P H B U)
    (h : ThreeLevels k Ω Γ a S P H L) (s : B.toSubmodule ≤ Submodule.span ℂ (Set.range P))
    {X} (hx : X ∈ H) (ht : traceLast X = 0) : X = 0 := by
  apply uncouple_injective
  change spread X = (0 : Super A A)
  apply super_ext
  intro Z
  have e : spread X * U = spread X := v.support.right _ ⟨_,hx,rfl⟩
  rw [← e,act_mul,h.kill_sectors hx ht _ (s (v.projection.range Z))]
  apply flat_injective
  rw [flat_zero,flat_act,zero_mulVec]

theorem Legs.scalar_bounds (v : Legs k Γ a S P H B U)
    (h : ThreeLevels k Ω Γ a S P H L) (s : B.toSubmodule ≤ Submodule.span ℂ (Set.range P)) :
    finrank ℂ S ≤ Fintype.card I ∧ finrank ℂ H ≤ Fintype.card I := by
  have hs : S.toSubmodule ≤ Submodule.span ℂ (Set.range P) := fun _ hx => s (v.lower hx)
  have he : finrank ℂ S ≤ Fintype.card I :=
    (Submodule.finrank_mono hs).trans (finrank_range_le_card P)
  let f : H →ₗ[ℂ] S := (partialTrace.comp H.subtype).codRestrict S.toSubmodule
    (fun X => h.trace X.property)
  refine ⟨he,(LinearMap.finrank_le_finrank_of_injective (f := f) ?_).trans he⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro X hx
  exact Subtype.ext (v.trace_injective h s X.property (congrArg Subtype.val hx))

end Holant.Tower

import Holant.LegProducts

/-!
# The algebra of all individual matrix legs

The range of the unit under realignment contains the one-copy algebra
and commutes with the old sectors. The reversed two-slot family shows
that the projection kills the entire trace-orthogonal complement.
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A I : Type} {a : Bundle A} [Fintype A] [DecidableEq A] [Fintype I]
  {k : Subfield ℂ} {P : I → Sq A} {S B : Subalgebra ℂ (Sq A)}
  {H : Submodule ℂ (Sq (A × A))} {L : Submodule ℂ (Sq (A × A × A))} {U : Super A A}

structure Legs (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (S : Subalgebra ℂ (Sq A))
    (P : I → Sq A) (H : Submodule ℂ (Sq (A × A))) (B : Subalgebra ℂ (Sq A))
    (U : Super A A) : Prop extends LegUnit k Γ a H U where
  lower : S ≤ B
  central : ∀ i X, X ∈ B → P i * X = X * P i
  projection : TraceProjection B U

theorem LegUnit.algebra (u : LegUnit k Γ a H U) (h : ThreeLevels k Ω Γ a S P H L) :
    ∃ B, Legs k Γ a S P H B U := by
  let K := (asEnd U).range
  have he (X : Sq A) : X ∈ K ↔ act U X = X := by
    refine ⟨?_,fun e => ⟨X,e⟩⟩
    rintro ⟨Y,rfl⟩
    change act U (act U Y) = act U Y
    rw [← act_mul,u.idem]
  let B := K.toSubalgebra ((he _).mpr (u.lower h S.one_mem))
    (fun X Y hx hy => (he _).mpr (u.product h ((he _).mp hx) ((he _).mp hy)))
  have hb (X) : X ∈ B ↔ act U X = X := he X
  refine ⟨B,u,fun X hx => (hb _).mpr (u.lower h hx),
    fun i X hx => u.comm h ((hb X).mp hx) i,⟨fun X => ⟨X,rfl⟩,fun X => (hb X).mp,?_⟩⟩
  intro X hx
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Z
  change (act (spread (realigned U)) X * Z).trace = _
  rw [spread_dual,Matrix.zero_mul,trace_zero]
  exact hx _ ((hb _).mpr (u.leg (h.reverse u.cell) Z))

omit [Fintype I] in
theorem Legs.faithful (v : Legs k Γ a S P H B U) : TraceFaithful B := by
  intro X hx e
  rw [← v.projection.fixes _ hx]
  exact v.projection.kills _ fun Y hy => (trace_mul_comm _ _).trans (e Y hy)

omit [Fintype I] in
theorem Legs.member (v : Legs k Γ a S P H B U) {X} (hx : X ∈ H) (Y : Sq A) :
    act (spread X) Y ∈ B := by
  rw [← v.toLegUnit.leg hx Y]
  exact v.projection.range _

theorem ThreeLevels.legs [IsAlgClosed k] [ConjField k]
    (h : ThreeLevels k Ω Γ a S P H L) :
    ∃ B, ∃ d : MatrixSystem B, Legs k Γ a S P H B d.proj := by
  obtain ⟨U,u⟩ := h.leg_unit
  obtain ⟨B,v⟩ := u.algebra h
  obtain ⟨d⟩ := v.faithful.system
  exact ⟨B,d,(d.projection_eq v.projection) ▸ v⟩

end Holant.Tower

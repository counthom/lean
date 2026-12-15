import Holant.LayerLaws

/-!
# Three levels suffice

The first two spaces realize the two maxima. The third is needed to
multiply matrix legs. No maximization over further menu changes is
required for the third space.
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A I : Type} {a : Bundle A} [Fintype A] [DecidableEq A] [Fintype I]
  {k : Subfield ℂ} {P : I → Sq A} {S : Subalgebra ℂ (Sq A)}
  {H : Submodule ℂ (Sq (A × A))} {L : Submodule ℂ (Sq (A × A × A))}

structure ThreeLevels (k : Subfield ℂ) (Ω Γ : Menu) (a : Bundle A)
    (S : Subalgebra ℂ (Sq A)) (P : I → Sq A) (H : Submodule ℂ (Sq (A × A)))
    (L : Submodule ℂ (Sq (A × A × A))) : Prop where
  axis : Axis k Γ a S P
  one : Room k Ω Γ a P S.toSubmodule
  two : Room k Ω Γ (a ⊙ₕ a) (both P P) H
  top : Room k Ω Γ (a ⊙ₕ a ⊙ₕ a) (both P (both P P)) L

theorem LocalPair.levels [IsAlgClosed k] [ConjField k] (h : LocalPair k Ω Γ a S P H)
    (o : OptimalPair k Γ a S P H) (hq : NoQ k Γ) :
    ∃ L, ThreeLevels k Ω Γ a S P H L := by
  obtain ⟨L,u⟩ := h.three hq
  have g := h.prior.over
  have p := h.axis.separated
  obtain ⟨i,hi,x⟩ := h.axis.shown
  have c := hi.copies g
  exact ⟨L,h.axis,⟨h.one hq,p,h.axis.shown,g⟩,
    ⟨h.two o hq,p.both p,h.axis.shown.double g,g⟩,
    ⟨u,p.both (p.both p),⟨i,hi,x.tensor (x.tensor x c) c⟩,g⟩⟩

omit [Fintype I] in
theorem sector_acts {X Y : Sq A} (h : Sector S X) (m : Y ∈ S)
    (c : ∀ Z ∈ S, Y * Z = Z * Y) (e : Y * Y = Y) (n : X * Y ≠ 0) : X * Y = X := by
  obtain ⟨z,hz⟩ := h.scalar Y m c
  have he : z • (X*Y) = (1:ℂ) • (X*Y) := by
    rw [← Matrix.smul_mul,← hz,Matrix.mul_assoc,e,one_smul]
  rw [smul_left_injective ℂ n he,one_smul] at hz
  exact hz

theorem Axis.complete (h : Axis k Γ a S P) {Y} (u : Sector S Y) : ∃ i, Y = P i := by
  obtain ⟨i,n⟩ : ∃ i, Y * P i ≠ 0 := by
    by_contra! e
    apply u.nonzero
    rw [← Matrix.mul_one Y,← h.total,Matrix.mul_sum]
    simp [e]
  have v := h.primitive i
  have g := u.central _ v.mem
  refine ⟨i,?_⟩
  exact ((sector_acts u v.mem v.central v.idempotent n).symm.trans g).trans
    (sector_acts v u.mem u.central u.idempotent (g ▸ n))

theorem Axis.traces (h : Axis k Γ a S P) (i : I) : (P i).trace ≠ 0 :=
  idempotent_trace_ne (h.primitive i).idempotent (h.primitive i).nonzero

namespace ThreeLevels

variable (h : ThreeLevels k Ω Γ a S P H L)
include h

theorem tensor (i : I) {X Y} (hx : X ∈ S) (hy : Y ∈ S) :
    (P i * X) ⊗ₖ (P i * Y) ∈ H := by
  have hh := h.two.tensor h.one.familyIn h.one.familyIn i hx hy
  have e (Z) (hz : Z ∈ S) : P i * Z * P i = P i * Z := by
    rw [Matrix.mul_assoc,← (h.axis.primitive i).central _ hz,← Matrix.mul_assoc,
      h.one.sep.idem]
  rwa [e X hx,e Y hy] at hh

theorem reverse {X} (hx : X ∈ H) : reversePair X ∈ H :=
  h.two.includes h.two.familyIn.flip ⟨_,hx,rfl⟩

theorem trace {X} (hx : X ∈ H) : traceLast X ∈ S :=
  h.one.includes (h.two.familyIn.trace h.one.sep h.axis.traces) ⟨_,hx,rfl⟩

theorem compose {X Y} (hx : X ∈ H) (hy : Y ∈ H) : contract X Y ∈ H :=
  h.two.splice h.two.familyIn h.two.familyIn h.one.sep h.one.sep h.axis.traces hx hy

theorem first {X Y} (hx : X ∈ H) (hy : Y ∈ L) : splice X Y ∈ L :=
  h.top.splice h.two.familyIn h.top.familyIn h.one.sep h.one.sep h.axis.traces hx hy

theorem pair {X Y} (hx : X ∈ L) (hy : Y ∈ L) :
    splice X (reindex (Equiv.prodComm _ _) Y) ∈ H := by
  refine h.two.splice h.top.familyIn h.top.familyIn.flip h.one.sep h.two.sep ?_ hx ⟨_,hy,rfl⟩
  intro i
  rw [both,trace_kronecker]
  exact mul_ne_zero (h.axis.traces i) (h.axis.traces i)

theorem measured (e : ∀ i, both P P i * realigned (1 : Super A A) ∈ H) :
    LevelPair S H := by
  refine ⟨h.two.sound,h.two.mult,?_,?_,fun _ x _ y => h.compose x y,fun _ => h.trace⟩
  · intro X u Y hy Z hz
    obtain ⟨i,rfl⟩ := h.axis.complete u
    exact h.tensor i hy hz
  intro X u
  obtain ⟨i,rfl⟩ := h.axis.complete u
  exact e i

end ThreeLevels
end Holant.Tower

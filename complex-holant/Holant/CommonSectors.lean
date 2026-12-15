import Holant.TracePersistence

/-!
# Coincidence of the central sectors

The realigned algebra gives its own central tests in a later menu.
Commuting idempotents persist, so these tests are already elements
of the original first optimum. Each nonzero overlap is equality.
-/

open Matrix Module
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A I J : Type} {a : Bundle A} [Fintype A] [DecidableEq A] [Fintype I]
  {k : Subfield ℂ} {P : I → Sq A} {S B : Subalgebra ℂ (Sq A)}
  {H : Submodule ℂ (Sq (A × A))} {U : Super A A}

structure SameSectors (P : I → Sq A) (Q : J → Sq A) : Prop where
  forward : ∀ i, ∃ j, P i = Q j
  backward : ∀ j, ∃ i, Q j = P i

variable {d : MatrixSystem B}

theorem Legs.old_mem [IsAlgClosed k]
    (v : Legs k Γ a S P H B U) (s : Axis k Γ a S P) (hg : Γ.over k)
    (d : MatrixSystem B) (j : d.X) : d.central j ∈ S := by
  obtain ⟨Δ,n,w,e,_,t⟩ := d.controls hg v.projection v.available
  let T := Algebra.adjoin ℂ (Set.range d.central)
  have nn : Normalized d.central := by
    rw [Normalized,← d.total]
    exact Submodule.sum_mem _ fun x _ => Submodule.subset_span (Set.mem_range_self x)
  have ht : Displayed k Δ a T := displayed_of_normal t.alphabet (t.controlDraw true) nn
  have hc := d.central_sector j
  have ht' : d.central j ∈ T := Algebra.subset_adjoin (Set.mem_range_self j)
  exact s.optimal.commuting e ((s.optimal.showable.keep e).sup ht) le_sup_left
    ((show T ≤ S ⊔ T from le_sup_right) ht') hc.idempotent
    (fun X hx => hc.central X (v.lower hx))

theorem Legs.common [IsAlgClosed k]
    (v : Legs k Γ a S P H B U) (s : Axis k Γ a S P) (hg : Γ.over k)
    (d : MatrixSystem B) : SameSectors P d.central := by
  have he (i j) (hn : P i * d.central j ≠ 0) : P i = d.central j := by
    have p := s.primitive i
    have q := d.central_sector j
    have c := v.central i _ q.mem
    have a1 := sector_acts p (v.old_mem s hg d j) (fun X hx => q.central X (v.lower hx))
      q.idempotent hn
    have a2 := sector_acts q (v.lower p.mem) (v.central i) p.idempotent (c ▸ hn)
    exact (a1.symm.trans c).trans a2
  constructor
  · intro i
    by_contra! h
    apply (s.primitive i).nonzero
    rw [← Matrix.mul_one (P i),← d.total,Matrix.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by_contra fun hn => h j (he i j hn)
  intro j
  by_contra! h
  apply d.central_ne j
  rw [← Matrix.one_mul (d.central j),← s.total,Matrix.sum_mul]
  exact Finset.sum_eq_zero fun i _ => by_contra fun hn => h i (he i j hn).symm

end Holant.Tower

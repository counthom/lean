import Holant.PhaseBatches

/-! # Pairing the dummy strands inside bounded vertex batches -/

noncomputable section
namespace Holant.Measurement.Batch
open Classical Finset

variable {K X H : Type} [Fintype K]

variable {E I : Type} [Fintype E] [DecidableEq X] [DecidableEq I]
    (kind : E → I) (pos neg : E → X)

def number (x : X) (j : I) : ℤ :=
  ∑ e, if pos e = x then (if kind e = j then 1 else 0) else 0

def profile (x : X) (j : I) := number kind pos x j - number kind neg x j

theorem sum_number (s : Finset X) (j : I) :
    ∑ x ∈ s, number kind pos x j =
      ((univ.filter (fun e => pos e ∈ s ∧ kind e = j)).card : ℤ) := by
  rw [card_filter,Nat.cast_sum]
  unfold number
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]
  by_cases h : pos i ∈ s <;> by_cases he : kind i = j <;> simp [h,he]

theorem total_profile [Fintype X] : ∑ x, profile kind pos neg x = 0 := by
  funext j
  simp only [profile,Finset.sum_apply,Pi.zero_apply,sum_sub_distrib,
    sum_number,mem_univ,true_and,sub_self]

theorem by_fibers {T : Type} [DecidableEq T] (f g : E → T)
    (h : ∀ t, Fintype.card {e // f e = t} = Fintype.card {e // g e = t}) :
    ∃ σ : Equiv.Perm E, ∀ e, g (σ e) = f e := by
  let u := fun t => Fintype.equivOfCardEq (h t)
  exact ⟨((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight u)).trans
    (Equiv.sigmaFiberEquiv g),fun e => (u (f e) ⟨e,rfl⟩).property⟩

variable [Fintype X]

theorem inside (a : X → Finset X)
    (h : ∀ y, ∑ x ∈ univ.filter (fun x => a x = a y), profile kind pos neg x = 0) :
    ∃ σ : Equiv.Perm E, ∀ e, a (neg (σ e)) = a (pos e) ∧ kind (σ e) = kind e := by
  have he (z : Finset X) : ∑ x ∈ univ.filter (fun x => a x = z), profile kind pos neg x = 0 := by
    by_cases hz : ∃ y, a y = z
    · obtain ⟨y,rfl⟩ := hz
      exact h y
    push Not at hz
    simp [hz]
  let f := fun (t : E → X) e => (a (t e), kind e)
  have hc : ∀ u, Fintype.card {e // f pos e = u} = Fintype.card {e // f neg e = u} := by
    rintro ⟨z,j⟩
    have e := congrFun (he z) j
    simp only [profile,Finset.sum_apply,Pi.zero_apply,sum_sub_distrib,sum_number,
      mem_filter,mem_univ,true_and,sub_eq_zero,Int.natCast_inj] at e
    simpa only [f,Fintype.card_subtype,Prod.mk.injEq] using e
  obtain ⟨σ,hσ⟩ := by_fibers (f pos) (f neg) hc
  exact ⟨σ,fun e => Prod.mk.inj (hσ e)⟩

/-- The bound depends only on the finite set of signed profiles.
The graph may have arbitrarily many vertices, edges and loops. -/
theorem uniform (v : K → I → ℤ) :
    ∃ B, ∀ {E X : Type} [Fintype E] [Fintype X] [DecidableEq X]
      (kind : E → I) (pos neg : E → X) (t : X → K), (∀ x, profile kind pos neg x = v (t x)) →
      ∃ (a : X → Finset X) (σ : Equiv.Perm E),
        (∀ y, (univ.filter (fun x => a x = a y)).card ≤ B) ∧
        ∀ e, a (neg (σ e)) = a (pos e) ∧ kind (σ e) = kind e := by
  obtain ⟨B,hb⟩ := bounded v
  refine ⟨B,?_⟩
  intro E X _ _ _ kind pos neg t ht
  have he := total_profile kind pos neg
  simp_rw [ht] at he
  obtain ⟨a,ha⟩ := batches t hb he
  obtain ⟨σ,hs⟩ := inside kind pos neg a (fun y => by simp_rw [ht]; exact (ha y).2)
  exact ⟨a,σ,fun y => (ha y).1,hs⟩

end Holant.Measurement.Batch

import Holant.CoordinateCut

/-! # Sector tests associated to set partitions -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Cut
open Classical

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] (π : A → I)

def fiber (i : I) := Q (fun x => π x = i)

omit [Fintype A] [Fintype I] in
theorem fiber_entry (i : I) (x y : A) :
    fiber π i x y = if x = y ∧ π x = i then 1 else 0 := by
  simp only [fiber,Q,diagonal_apply,ite_and]

omit [Fintype A] [Fintype I] in
theorem fiber_over (k : Subfield ℂ) (i : I) : Over k (fiber π i) := over _ _

omit [DecidableEq A] in
def sectors (h : Function.Surjective π) : Sectors A I where
  proj := fiber π
  nonzero i := by
    obtain ⟨x,hx⟩ := h i
    intro he
    have := congrArg (fun M => M x x) he
    simp [fiber_entry,hx] at this
  disjoint i j := by
    rw [fiber,fiber,Q,Q,diagonal_mul_diagonal]
    ext x y
    by_cases hij : i = j
    · subst j
      simp [diagonal_apply]; split_ifs <;> rfl
    have he : π x = i → π x ≠ j := by grind
    by_cases hi : π x = i <;> simp [hij,hi,diagonal_apply]
  total := by
    ext x y
    by_cases h : x = y <;> simp [Matrix.sum_apply,fiber_entry,one_apply,h]

omit [Fintype A] in
theorem agreement_eq :
    agreement (fiber π) = Q (fun i : A × A => π i.1 = π i.2) := by
  ext ⟨i,j⟩ ⟨p,q⟩
  by_cases hi : i = p
  · subst p
    by_cases hj : j = q
    · subst q
      simp [agreement,Matrix.sum_apply,fiber_entry,Q,eq_comm]
    simp [agreement,Matrix.sum_apply,fiber_entry,Q,hj]
  simp [agreement,Matrix.sum_apply,fiber_entry,Q,hi]

theorem labels [Nonempty I] {Γ : Menu} {k : Subfield ℂ} {a : Bundle A}
    (h : Function.Surjective π) (hg : Γ.over k)
    (ht : Admits k Γ (a ⊙ₕ a) (a ⊙ₕ a) (Q (fun i : A × A => π i.1 = π i.2))) :
    ∃ (Δ : Menu) (n : ℕ), Extends k Γ Δ ∧ Labels k Δ n a (fiber π) := by
  obtain rfl : (inferInstance : DecidableEq A) = Classical.typeDecidableEq A :=
    Subsingleton.elim _ _
  rw [← agreement_eq] at ht
  obtain ⟨Λ,e,he⟩ := ht.realize hg
  obtain ⟨Δ,n,f,hf⟩ := Extends.labels (sectors π h) e.over (fiber_over π k) he
  exact ⟨Δ,n,e.trans f,hf⟩

end Holant.Cut

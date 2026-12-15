import Holant.Mixing

/-!
# Realizing the classical alphabet on the original boundary

A nonzero full-support drawing exists by the open product test. Its
diagonal is an invertible cone point, so one inverse supplies the constant
one drawing. The singleton controls then transport the label alphabet
with no weights at all.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B] {k : Subfield ℂ}
  {Γ : Menu} {a b : Bundle A} {c d : Bundle B}

theorem HasMap.convert (h : HasMap k Γ a b 1) {x : A → ℂ} (hx : Draw k Γ b x) :
    Draw k Γ a x := by
  apply Draw.without_change (Draw.applyRight (a := b) h hx)
  intro j
  simp [one_apply]

omit [Fintype A] in
theorem HasMap.convertPair (h : HasMap k Γ a b 1) (g : HasMap k Γ c d 1) :
    HasMap k Γ (a ⊙ₕ c) (b ⊙ₕ d) 1 := by
  rw [← one_kronecker_one]
  exact Draw.tensorMap h g

theorem Alphabet.convert (hb : Alphabet k Γ b)
    (h : ∀ s, HasMap k Γ (a.side s) (b.side s) 1) : Alphabet k Γ a where
  pin s i := (h s).convert (hb.pin s i)
  copy r s t := ((h r).convertPair ((h s).convertPair (h t))).convert (hb.copy r s t)

namespace Replica

omit [DecidableEq A] in
theorem CopyCone.full (hc : CopyCone k Γ a) :
    ∃ x, Draw k Γ a x ∧ ∀ i, x i ≠ 0 := by
  obtain ⟨i⟩ := a.nonempty
  have hn := hc.ones.nonzero (fun e => one_ne_zero (congrFun e i))
  have hp := PolyFn.prod (v := id) (fun j => PolyFn.var (id : (A → ℂ) → _) j)
  by_contra! h
  have he := hp.zero hn fun y hy => by
    obtain ⟨j,hj⟩ := h y hy
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  simp at he

theorem CopyCone.constant (hc : CopyCone k Γ a) : Adjoin k Γ a (fun _ => 1) := by
  intro Δ e
  obtain ⟨x,hx,h⟩ := (hc.keep e).full
  have hu : IsUnit (diagonal x) := isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (h i))
  have ho : Over k (diagonal x) := by
    intro i j
    rw [diagonal_apply]
    split
    · exact hx.over e.over _
    · exact k.zero_mem
  have hv := ((hc.keep e).diagonalize (.actual hx)).admits hu ho
  obtain ⟨Λ,g,hg⟩ := (hv.inverse hu).realize e.over
  refine ⟨Λ,g,?_⟩
  apply Draw.without_change (Draw.applyRight (a := a) hg (hx.keep g))
  intro i
  simp [inv_diagonal,diagonal_apply]
  exact congrFun (Ring.inverse_mul_cancel x (Pi.isUnit_iff.mpr fun j => isUnit_iff_ne_zero.mpr (h j))) i

variable [Nonempty A] {n : ℕ}

theorem forward (h : Labels k Γ n a (Cut.fiber id)) (hx : Draw k Γ a (fun _ => 1)) :
    HasMap k Γ a (label A n) 1 := by
  have hh := Draw.applyRight (a := a)
    (.perm (.symm (.assoc _ _ _)) (h.controlDraw false)) hx
  apply Draw.without_change (Draw.perm (.comm _ _) hh)
  rintro ⟨i,j⟩
  by_cases he : i = j <;> simp [Cut.fiber_entry,he,one_apply]

theorem backward (h : Labels k Γ n a (Cut.fiber id)) (hx : Draw k Γ a.dual (fun _ => 1)) :
    HasMap k Γ a.dual (label A n).dual 1 := by
  have hh := Draw.applyLeft (a := a) hx
    (.perm ((Bundle.Perm.symm (.assoc _ _ _)).trans ((Bundle.Perm.prod (.comm _ _) (.refl _)).trans (.assoc _ _ _)))
      (h.controlDraw true))
  unfold HasMap
  rw [Bundle.dual_dual]
  apply Draw.without_change (Draw.perm (.comm _ _) hh)
  rintro ⟨i,j⟩
  by_cases he : i = j
  · simp [Cut.fiber_entry,he,one_apply]
  have hee (u : A) : ¬ (u = i ∧ u = j) := by grind
  simp [Cut.fiber_entry,he,one_apply,hee]

omit [Nonempty A] in
theorem CopyCone.alphabet [IsAlgClosed k] [ConjField k] (hc : CopyCone k Γ a)
    (hq : NoQ k Γ) (hg : Γ.over k) : ∃ Δ, Extends k Γ Δ ∧ Alphabet k Δ a := by
  have : Nonempty A := a.nonempty
  obtain ⟨Λ,e,hx,hy⟩ := hc.constant.together hc.dual.constant hg
  obtain ⟨Δ,n,g,h⟩ := (hc.keep e).labels (hq.later e.reach) e.over
  refine ⟨Δ,e.trans g,h.alphabet.convert ?_⟩
  rintro (_|_)
  · exact backward h (hy.keep g)
  · exact forward h (hx.keep g)

end Replica
end Holant

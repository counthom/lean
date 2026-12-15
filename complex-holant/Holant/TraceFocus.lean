import Holant.TraceAction

/-!
# An idempotent on a simple constituent

Minimize just the original rank subject to nonzero action. No structure
theorem for irreducible matrix algebras is required.
-/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Action C V}

structure Focus (ρ : Action C V) where
  e : Sq A
  mem : e ∈ C.S
  idem : IsIdempotentElem e
  nz : ρ.act e ≠ 0
  least : ∀ s ∈ C.S, ρ.act s ≠ 0 → e.rank ≤ s.rank

theorem Action.irreducible.focus (h : ρ.irreducible) [Nontrivial V] : Nonempty (Focus ρ) := by
  have a : ∃ n : ℕ, ∃ s ∈ C.S, ρ.act s ≠ 0 ∧ s.rank = n := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    obtain ⟨s,u,v⟩ := h.hit hx (show LinearMap.id (M := V) (R := ℂ) ≠ 0 from
      fun l => hx (LinearMap.congr_fun l x))
    exact ⟨_,s,u,fun q => v (LinearMap.congr_fun q x),rfl⟩
  obtain ⟨s,u,n,d⟩ := Nat.find_spec a
  have m (t) (l : t ∈ C.S) (g : ρ.act t ≠ 0) : s.rank ≤ t.rank :=
    d.trans_le (Nat.find_min' a ⟨t,l,g,rfl⟩)
  obtain ⟨x,hx⟩ := Action.test n
  obtain ⟨t,l,g⟩ := h.hit hx n
  have p : ρ.act (s*t*s) ≠ 0 := by
    intro w
    have r := LinearMap.congr_fun w x
    rw [Action.apply_mul (C.mul u l) u,Action.apply_mul u l] at r
    exact g r
  obtain ⟨e,he,i,q,k⟩ := Context.local_id u l (m _ (C.mul (C.mul u l) u) p)
  refine ⟨e,he,i,?_,fun b hb r => k.trans (m _ hb r)⟩
  intro w
  exact hx (by
    calc ρ.act s x = ρ.act (e*s) x := by rw [q]
         _ = 0 := by rw [Action.apply_mul he u,w]; rfl)

namespace Focus
variable (F : Focus ρ)

theorem corner : Corner C F.e F.e := ⟨F.mem,F.idem.eq,F.idem.eq⟩

theorem trace : F.e.trace ≠ 0 := by
  intro l
  exact F.nz ((congrArg ρ.act (Residual.idempotent_eq_zero_of_trace_eq_zero F.idem l)).trans
    (map_zero _))

abbrev space := LinearMap.range (ρ.act F.e)

def p : V →ₗ[ℂ] F.space := (ρ.act F.e).rangeRestrict

theorem fixed (x : F.space) : ρ.act F.e x.val = x.val := by
  obtain ⟨x,y,rfl⟩ := x
  rw [← Action.apply_mul F.mem F.mem,F.idem.eq]

theorem retract (x : F.space) : F.p x.val = x := Subtype.ext (F.fixed x)

theorem nontrivial : Nontrivial F.space := by
  obtain ⟨x,hx⟩ := Action.test F.nz
  exact ⟨F.p x,0,fun h => hx (congrArg Subtype.val h)⟩

theorem compress (u : s ∈ C.S) : Corner C F.e (F.e*s*F.e) := by
  refine ⟨C.mul (C.mul F.mem u) F.mem,?_,?_⟩
  · rw [← mul_assoc,← mul_assoc,F.idem.eq]
  · rw [mul_assoc,F.idem.eq]

end Focus
end Holant.Visibility

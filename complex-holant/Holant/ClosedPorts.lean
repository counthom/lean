import Holant.NestedAtlas

/-!
# A finite list closed under all subsequent rank reductions

If an edge is not shortened, retain its original type. Thus the
sublist obtained by retaining all types up to any fixed size works
on its own. Independent lists can also be concatenated.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica
variable {Γ Δ Ω : Menu} {k : Subfield ℂ}
    {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {a : Bundle A} {b : Bundle B} {p q : Port}
variable {ps qs : List Port} {r : Port}

def permitted (ps : List Port) (p : Port) := p :: ps.filter fun q => q.size < p.size

theorem mem_permitted : q ∈ permitted ps p ↔ q = p ∨ q ∈ ps ∧ q.size < p.size := by
  simp [permitted]

theorem permitted_subset (m : p ∈ ps) : permitted ps p ⊆ ps := by
  intro q h
  rcases mem_permitted.mp h with rfl|t
  · exact m
  exact t.1

theorem full_projector {P : Sq p.ι} (h : IsIdempotentElem P) (r : p.size ≤ P.rank) : P = 1 :=
  (unit_of_rank r).mul_left_cancel (h.eq.trans (Matrix.mul_one P).symm)

theorem identity_encoding (h : Has k Γ p.wire 1) : Nonempty (Encoding k Γ p p 1) :=
  ⟨1,1,Matrix.one_mul _,Matrix.one_mul _,coneMap_of_has h,coneMap_of_has h⟩

structure ClosedPorts (k : Subfield ℂ) (Γ : Menu) (ps : List Port) : Prop where
  ready : Ready k Γ ps
  covers : ∀ {Δ}, Passage k Γ Δ → ∀ p ∈ ps, ∀ P, ConeMap k Δ p.wire p.wire P →
    IsIdempotentElem P → P ≠ 0 → ∃ q ∈ ps, Nonempty (Encoding k Δ p q P)

theorem FutureAtlas.closed (a : FutureAtlas k Γ p ps) : ClosedPorts k Γ ps := by
  refine ⟨a.ready,?_⟩
  intro Δ t q hq P u h n
  exact ((a.parts q hq).move t).cover (a.future t) u h n

namespace ClosedPorts

theorem later (a : ClosedPorts k Γ ps) (e : Passage k Γ Δ) : ClosedPorts k Δ ps :=
  ⟨fun z hz => e.identity (a.ready z hz),fun f => a.covers (e.trans f)⟩

theorem append (a : ClosedPorts k Γ ps) (b : ClosedPorts k Γ qs) :
    ClosedPorts k Γ (ps ++ qs) := by
  refine ⟨fun q m => (List.mem_append.mp m).elim (a.ready q) (b.ready q),?_⟩
  intro Δ e q m P u h n
  rcases List.mem_append.mp m with t|t
  · obtain ⟨r,l,v⟩ := a.covers e q t P u h n
    exact ⟨r,List.mem_append_left _ l,v⟩
  obtain ⟨r,l,v⟩ := b.covers e q t P u h n
  exact ⟨r,List.mem_append_right _ l,v⟩

theorem restrict (a : ClosedPorts k Γ ps) (sub : qs ⊆ ps)
    (low : ∀ q ∈ qs, ∀ r ∈ ps, r.size < q.size → r ∈ qs) : ClosedPorts k Γ qs := by
  refine ⟨fun q m => a.ready q (sub m),?_⟩
  intro Δ e q m P u h n
  by_cases f : q.size ≤ P.rank
  · rw [full_projector h f]
    exact ⟨q,m,identity_encoding (e.identity (a.ready q (sub m)))⟩
  obtain ⟨r,l,⟨d⟩⟩ := a.covers e q (sub m) P u h n
  exact ⟨r,low q m r l (d.rank.trans_lt (lt_of_not_ge f)),⟨d⟩⟩

theorem atlas (a : ClosedPorts k Γ ps) (e : Passage k Γ Δ) (m : p ∈ ps) :
    Atlas k Δ Δ p (permitted ps p) := by
  refine ⟨.start e.reach.over,fun z hz => e.identity (a.ready z (permitted_subset m hz)),?_,?_⟩
  · intro q h
    rcases mem_permitted.mp h with rfl|t
    · exact le_rfl
    exact t.2.le
  intro P u h n
  by_cases f : p.size ≤ P.rank
  · rw [full_projector h f]
    exact ⟨p,mem_permitted.mpr (.inl rfl),identity_encoding (e.identity (a.ready p m))⟩
  obtain ⟨r,l,⟨d⟩⟩ := a.covers e p m P u h n
  exact ⟨r,mem_permitted.mpr (.inr ⟨l,d.rank.trans_lt (lt_of_not_ge f)⟩),⟨d⟩⟩

end ClosedPorts
end Holant.Tower

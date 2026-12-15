import Holant.PhaseLines

/-!
# A simultaneous layer of measurements

The support calculation retains the residual types. The single-copy
calculation can use every sector of each residual type independently.
Neither branch retains a measured type as an ordinary wire.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {ps rs qs : List Port} {b : ℕ}

/-- In order, the lists record all input types, the residual types
and their named sectors. The last index counts measured types. -/
inductive Phase (k : Subfield ℂ) (Γ : Menu) (v : J → J ⊕ J → ℤ) :
    List Port → List Port → List Port → ℕ → Prop
  | nil : Phase k Γ v [] [] [] 0
  | remove {p : Port} {ps rs qs b}
      (large : 1 < p.size) (measurement : Measured k Γ p.wire v) (tail : Phase k Γ v ps rs qs b) :
      Phase k Γ v (p :: ps) rs qs (b+1)
  | retain {p : Port} {s : Layout.Sectors p.ι} {u : ∀ i, Bundle (s.V i)} {ps rs qs b}
      (sectors : Prepared k Γ p s u) (tail : Phase k Γ v ps rs qs b) :
      Phase k Γ v (p :: ps) (p :: rs) (children s u ++ qs) b

namespace Phase

theorem keep (h : Phase k Γ v ps rs qs b) (e : Extends k Γ Δ) : Phase k Δ v ps rs qs b := by
  induction h with
  | nil => exact .nil
  | remove l m _ ih => exact .remove l (m.keep e) ih
  | retain s _ ih => exact .retain (s.keep e) ih

theorem bound (h : Phase k Γ v ps rs qs b) : weight qs + b ≤ weight ps := by
  induction h with
  | nil => simp
  | @remove p ps rs qs b l m _ ih =>
    rw [weight]
    have := Diagram.units_pos l
    omega
  | @retain p s u ps rs qs b r _ ih =>
    rw [weight,weight_append]
    have hs : weight (children s u) ≤ Diagram.units p.size := weight_children s u
    omega

theorem ready (h : Phase k Γ v ps rs qs b) : Ready k Γ qs := by
  induction h with
  | nil => simp [Ready]
  | remove _ _ _ ih => exact ih
  | retain s _ ih =>
    intro p hp
    exact (List.mem_append.mp hp).elim (s.ready p) (ih p)

theorem residual (h : Phase k Γ v ps rs qs b) :
    ∀ p ∈ rs, ∃ s : Layout.Sectors p.ι, ResidualData k Γ p.wire s := by
  induction h with
  | nil => simp
  | remove _ _ _ ih => exact ih
  | retain r _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|e
    · exact ⟨_,r.residual⟩
    exact ih p e

theorem zero (h : Phase k Γ v ps rs qs b) (hb : b = 0) : rs = ps := by
  induction h with
  | nil => rfl
  | remove => contradiction
  | retain _ _ ih => rw [ih hb]

theorem prepare (hg : Γ.over k)
    (h : ∀ p ∈ ps, (1 < p.size ∧ Measured k Γ p.wire v) ∨ ResidualWire k Γ p.wire) :
    ∃ (Δ : Menu) (rs qs : List Port) (b : ℕ), Extends k Γ Δ ∧ Phase k Δ v ps rs qs b := by
  induction ps with
  | nil => exact ⟨Γ,[],[],0,.start hg,.nil⟩
  | cons p ps ih =>
    obtain ⟨Ω,rs,qs,b,e,d⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rcases h p List.mem_cons_self with ⟨l,m⟩|r
    · exact ⟨Ω,rs,qs,b+1,e,.remove l (m.keep e) d⟩
    obtain ⟨Δ,s,u,f,r⟩ := prepare_all (p := p) e.over (r.keep e)
    exact ⟨Δ,p :: rs,children s u ++ qs,b,e.trans f,.retain r (d.keep f)⟩

end Phase
end Holant.Tower

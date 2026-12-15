import Holant.PortUnits

/-!
# Termination and simultaneous resolution of all physical wires

Replacing one wire by two strictly smaller ones decreases the sum of
the dimension weights. The two child types are retained
in the same work list as all the other types. Restoring a split after
the recursive call only enlarges the final menu.
-/

open Matrix Module
noncomputable section
namespace Holant
open Classical Replica Measurement

variable {Γ Δ : Menu} {k : Subfield ℂ} {A J : Type} [Fintype A] [DecidableEq A]
  [Fintype J] [DecidableEq J] [Nonempty J] {a : Bundle A} {v : J → J ⊕ J → ℤ}

theorem Measurement.Measured.keep (h : Measured k Γ a v) (e : Extends k Γ Δ) :
    Measured k Δ a v := by
  obtain ⟨B,f,n,D,g,d,b,G,p,q,S,U,h,t⟩ := h
  exact ⟨B,f,n,D,g,d,b,G,p,q,S,U,h,t.keep e⟩

namespace Tower

inductive Resolved (k : Subfield ℂ) (Γ : Menu) (v : J → J ⊕ J → ℤ) : Port → Prop
  | residual {p : Port} (h : ResidualWire k Γ p.wire) : Resolved k Γ v p
  | measured {p : Port} (h : Measured k Γ p.wire v) : Resolved k Γ v p
  | split {p b c : Port} (hb : b.size < p.size) (hc : c.size < p.size)
      (g : Factorization k Γ p.wire b.wire c.wire)
      (left : Resolved k Γ v b) (right : Resolved k Γ v c) : Resolved k Γ v p

theorem Resolved.keep {p} (h : Resolved k Γ v p) (e : Extends k Γ Δ) :
    Resolved k Δ v p := by
  induction h with
  | residual r => exact .residual (r.keep e)
  | measured m => exact .measured (m.keep e)
  | split b c g _ _ u w => exact .split b c (g.keep e) u w

def weight : List Port → ℕ
  | [] => 0
  | p :: ps => Diagram.units p.size + weight ps

theorem weight_append (xs ys : List Port) : weight (xs ++ ys) = weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons p xs h => simp [weight,h,add_assoc]

theorem weight_decrease (xs ys : List Port) {p b c : Port}
    (hb : b.size < p.size) (hc : c.size < p.size) :
    weight (xs ++ b :: c :: ys) < weight (xs ++ p :: ys) := by
  rw [weight_append,weight_append,weight,weight,weight]
  have : Nonempty b.ι := b.wire.nonempty
  have t := Diagram.units_split (show 0 < b.size from Fintype.card_pos) hb hc
  omega

def Resolution (k : Subfield ℂ) (Γ : Menu) (ps : List Port) :=
  ∃ (N : ℕ) (_ : Nonempty (Index (2 * N)))
    (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ),
    0 < N ∧ Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧
    IntegerRows (2 * N) v ∧ ∀ p ∈ ps, Resolved k Γ v p

def Ready (k : Subfield ℂ) (Γ : Menu) (ps : List Port) :=
  ∀ p ∈ ps, Has k Γ p.wire 1

theorem Resolution.back {xs ys} {p b c : Port} (e : Extends k Γ Δ)
    (g : Factorization k Δ p.wire b.wire c.wire) (hb : b.size < p.size)
    (hc : c.size < p.size) (h : Resolution k Γ (xs ++ b :: c :: ys)) :
    Resolution k Δ (xs ++ p :: ys) := by
  obtain ⟨N,f,v,m,d,r,u⟩ := h
  have w (z) (hz : z ∈ xs ++ b :: c :: ys) := (u z hz).keep e
  refine ⟨N,f,v,m,d,r,fun z hz => ?_⟩
  rcases List.mem_append.mp hz with t|t
  · exact w z (List.mem_append.mpr (Or.inl t))
  rcases List.mem_cons.mp t with rfl|t
  · exact .split hb hc g (w b (by simp)) (w c (by simp))
  exact w z (by simp [t])

variable [IsAlgClosed k] [ConjField k]

theorem resolve_list {Γ : Menu} (ps : List Port) (hg : Γ.over k) (hq : NoQ k Γ) (id : Ready k Γ ps) :
    ∃ Δ, Passage k Γ Δ ∧ Resolution k Δ ps := by
  obtain ⟨Λ,e,h⟩ := split_or_finish (T := Fin ps.length)
    (W := fun j => (ps.get j).ι) (w := fun j => (ps.get j).wire) hg hq
    (fun j => id _ (List.get_mem _ j))
  rcases h with ⟨j,s⟩|⟨N,f,v,p,d,r,m⟩
  · let z := ps.get j
    have hz : z ∈ ps := List.get_mem _ _
    obtain ⟨xs,ys,he⟩ := List.mem_iff_append.mp hz
    obtain ⟨Ω,b,c,u,hb,hc,g⟩ := s.factors
    have y : Passage k Γ Ω := e.trans (.enlarge u)
    have i : Ready k Ω (xs ++ b :: c :: ys) := by
      intro q hq
      obtain ⟨ib,ic⟩ := g.identities u.over
      rcases List.mem_append.mp hq with h|h
      · exact y.identity (id _ (by rw [he]; exact List.mem_append.mpr (Or.inl h)))
      rcases List.mem_cons.mp h with rfl|h
      · exact ib
      rcases List.mem_cons.mp h with rfl|h
      · exact ic
      exact y.identity (id _ (by rw [he]; simp [h]))
    have lt : weight (xs ++ b :: c :: ys) < weight ps :=
      (weight_decrease xs ys (p := z) hb hc).trans_eq (congrArg weight he.symm)
    obtain ⟨Θ,t,l⟩ := resolve_list _ u.over (hq.later y.reach) i
    obtain ⟨Δ,w,g'⟩ := g.later u.over t
    refine ⟨Δ,y.trans (t.trans (.enlarge w)),?_⟩
    exact (congrArg (Resolution k Δ) he).mpr (l.back (p := z) w g' hb hc)
  refine ⟨Λ,e,N,f,v,p,d,r,fun z hz => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
  rcases m i with a|b
  · exact .measured a
  exact .residual b
termination_by weight ps
decreasing_by exact lt

end Tower
end Holant

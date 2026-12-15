import Holant.RankCost

/-!
# One finite atlas for every later menu

The finite family is chosen after a single passage. It works unchanged
after arbitrary subsequent extensions and simultaneous orbit limits.
Only the numerical converters are transported.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica
variable {Γ Δ Ω : Menu} {k : Subfield ℂ}
    {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {a : Bundle A} {b : Bundle B} {p q : Port}

theorem simultaneous_maxima (hg : Γ.over k) (p : Port) (s : Finset (PositiveRanks p)) :
    ∃ Δ, Passage k Γ Δ ∧ ∀ r ∈ s,
      ∃ (n : ℕ) (c : Fin n → Retraction k Δ p.wire (Fin r.val.val)), Retraction.Maximal c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Γ,.enlarge (.start hg),by simp⟩
  | @insert i t _ ih =>
    obtain ⟨Ω,v,f⟩ := ih
    obtain ⟨Δ,n,c,u,h⟩ := Retraction.maximize v.reach.over p.wire (Fin i.val.val)
    refine ⟨Δ,v.trans u,?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|a
    · exact ⟨n,c,h⟩
    obtain ⟨l,d,m⟩ := f r a
    obtain ⟨z,g,_⟩ := m.move u
    exact ⟨l,z,g⟩

def Retracts (k : Subfield ℂ) (Γ : Menu) (p q : Port) :=
  ∃ (T : Matrix p.ι q.ι ℂ) (R : Matrix q.ι p.ι ℂ), R * T = 1 ∧
    ConeMap k Γ p.wire q.wire T ∧ ConeMap k Γ q.wire p.wire R

theorem Retracts.move (h : Retracts k Γ p q) (e : Passage k Γ Δ) : Retracts k Δ p q := by
  obtain ⟨T,R,r,m,n⟩ := h
  obtain ⟨v,hv,t⟩ := e.limit
  obtain ⟨T',c,x⟩ := transport_rect m hv t
  obtain ⟨R',d,y⟩ := transport_rect n hv t
  have g := d.close c
  rw [r] at g
  exact ⟨T',R',g.unique .one hv,x,y⟩

structure FutureAtlas (k : Subfield ℂ) (Γ : Menu) (p : Port) (ps : List Port) : Prop where
  ready : Ready k Γ ps
  sizes : ∀ q ∈ ps, q.size ≤ p.size
  parts : ∀ q ∈ ps, Retracts k Γ p q
  future : ∀ {Δ}, Passage k Γ Δ → Atlas k Δ Δ p ps

theorem positive_rank {P : Sq p.ι} (h : IsIdempotentElem P) (u : P ≠ 0) : 0 < P.rank := by
  obtain ⟨J,L,hj,_⟩ := split_projection h
  by_contra! hz
  have z : IsEmpty (Fin P.rank) := ⟨fun i => (Nat.not_lt_of_le hz (Nat.zero_le _ |>.trans_lt i.isLt))⟩
  apply u
  rw [← hj]
  ext
  simp [mul_apply]

theorem future_atlas [IsAlgClosed k] (hg : Γ.over k) (p : Port) :
    ∃ Δ ps, Passage k Γ Δ ∧ FutureAtlas k Δ p ps ∧
      ps.length ≤ chartBound p ∧ weight ps ≤ depthBound p.size := by
  obtain ⟨Δ,e,g⟩ := simultaneous_maxima hg p Finset.univ
  choose n c h using fun r => g r (Finset.mem_univ _)
  let I := Σ r : PositiveRanks p, Fin (n r)
  let loc (i : I) := port (c i.1 i.2).wire
  let ps := Finset.univ.toList.map loc
  have mem (q : Port) : q ∈ ps ↔ ∃ i, loc i = q := by simp [ps]
  have ready : Ready k Δ ps := by
    intro q hq
    obtain ⟨i,rfl⟩ := (mem _).mp hq
    exact (c i.1 i.2).ready
  have size (q) (hq : q ∈ ps) : q.size ≤ p.size := by
    obtain ⟨i,rfl⟩ := (mem _).mp hq
    exact (Fintype.card_fin _).le.trans (Nat.le_of_lt_succ i.1.val.isLt)
  refine ⟨Δ,ps,e,⟨ready,size,?_,?_⟩,?_⟩
  · intro q hq
    obtain ⟨i,rfl⟩ := (mem _).mp hq
    let d := c i.1 i.2
    exact ⟨d.T,d.R,d.left,d.put,d.read⟩
  · intro Ω v
    refine ⟨.start v.reach.over,fun q hq => v.identity (ready q hq),size,?_⟩
    intro P u z w
    obtain ⟨J,L,r,l⟩ := split_projection z
    let b : PositiveRanks p := ⟨⟨P.rank,Nat.lt_succ_of_le (rank_le_card_width P)⟩,positive_rank z w⟩
    have : Nonempty (Fin b.val.val) := ⟨⟨0,b.property⟩⟩
    rw [← r] at u ⊢
    obtain ⟨i,d⟩ := (h b).further v u l
    exact ⟨_,(mem _).mpr ⟨⟨b,i⟩,rfl⟩,d⟩
  have cost := chart_cost p n loc (fun _ => Fintype.card_fin _) (fun r => by
    simpa only [Port.size,Fintype.card_fin] using (h r).1.bound)
  constructor
  · have count (xs : List Port) : (xs.map (fun _ => (1 : ℕ))).sum = xs.length := by
      induction xs with
      | nil => rfl
      | cons _ xs ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,add_comm]
    exact (count ps).symm.le.trans (cost (fun _ => 1))
  rw [weight_map]
  exact cost Diagram.units

end Holant.Tower

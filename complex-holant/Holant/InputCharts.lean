import Holant.UniformCharts
import Holant.PhaseTree

/-!
# A finite list of input wires for every possible active rank

All charts for every positive rank are available simultaneously.
Their choice and the enlarged menu are independent of the graph.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}

structure Encoding (k : Subfield ℂ) (Δ : Menu) (p q : Port) (P : Sq p.ι) where
  J : Matrix p.ι q.ι ℂ
  L : Matrix q.ι p.ι ℂ
  left : L * J = 1
  image : J * L = P
  put : ConeMap k Δ p.wire q.wire J
  read : ConeMap k Δ q.wire p.wire L

structure Atlas (k : Subfield ℂ) (Γ Δ : Menu) (p : Port) (ps : List Port) : Prop where
  extension : Extends k Γ Δ
  ready : Ready k Δ ps
  sizes : ∀ q ∈ ps, q.size ≤ p.size
  covers : ∀ P, ConeMap k Γ p.wire p.wire P → IsIdempotentElem P → P ≠ 0 →
    ∃ q ∈ ps, Nonempty (Encoding k Δ p q P)

abbrev PositiveRanks (p : Port) := {r : Fin (p.size + 1) // 0 < r.val}

theorem input_charts [IsAlgClosed k] (hg : Γ.over k) (p : Port) :
    ∃ Δ ps, Atlas k Γ Δ p ps := by
  let B (r : PositiveRanks p) := Fin r.val.val
  let : ∀ r, Nonempty (B r) := fun r => ⟨⟨0,r.property⟩⟩
  choose t ht using fun r => finite_candidates (B := B r) hg p.wire
  let I := Σ r, (t r : Type)
  let d (i : I) := i.2.val
  obtain ⟨Δ,e,b⟩ := finite_extensions hg (fun i Ω => (d i).Named Ω)
    (fun _ _ _ a f => a.keep f) (fun i _ u => (d i).step u)
  choose w put read using b
  let loc (i : I) := port (w i)
  let ps := Finset.univ.toList.map loc
  have hp (q : Port) : q ∈ ps ↔ ∃ i, loc i = q := by simp [ps]
  refine ⟨Δ,ps,e,?_,?_,?_⟩
  · intro q hq
    obtain ⟨i,rfl⟩ := (hp q).mp hq
    exact (d i).left ▸ HasMap.mul (read i) (put i)
  · intro q hq
    obtain ⟨i,rfl⟩ := (hp q).mp hq
    exact (Fintype.card_fin _).le.trans (Nat.le_of_lt_succ i.1.val.isLt)
  intro P hc hi hn
  obtain ⟨J,L,hj,hl⟩ := split_projection hi
  have pos : 0 < P.rank := by
    by_contra! h
    have z : IsEmpty (Fin P.rank) := ⟨fun i => (Nat.not_lt_of_le h (Nat.zero_le _ |>.trans_lt i.isLt))⟩
    apply hn
    rw [← hj]
    ext
    simp [Matrix.mul_apply]
  let r : PositiveRanks p := ⟨⟨P.rank,Nat.lt_succ_of_le (rank_le_card_width P)⟩,pos⟩
  have u : ConeMap k Γ p.wire p.wire (J*L) := hj.symm ▸ hc
  obtain ⟨v,hv,hu⟩ := ht r J L u hl
  let i : I := ⟨r,v,hv⟩
  let c : Chart k Γ p.wire (B r) := ⟨v.T,v.R,Δ,w i,e,v.left,put i,read i⟩
  obtain ⟨U,V,g,f,x,y⟩ := c.encode u hl hu
  exact ⟨loc i,(hp _).mpr ⟨i,rfl⟩,⟨U,V,g,f.trans hj,x,y⟩⟩

end Holant.Tower

import Holant.FutureAtlas

/-!
# A second compression needs no new port names

A projector on an encoded port is also a projector on the original
port by extending it by zero. The same list covers every such projector
and every further iterate, including after a common change of menu.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica
variable {Γ Δ Ω : Menu} {k : Subfield ℂ}
    {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {a : Bundle A} {b : Bundle B} {p q : Port}
variable {ps qs : List Port} {r : Port}

theorem Retracts.trans (h : Retracts k Γ p q) (g : Retracts k Γ q r) : Retracts k Γ p r := by
  obtain ⟨J,L,s,u,t⟩ := h
  obtain ⟨A,B,f,w,v⟩ := g
  exact ⟨J*A,B*L,by rw [Matrix.mul_assoc,← Matrix.mul_assoc L,s,Matrix.one_mul,f],
    u.mul w,v.mul t⟩

theorem Retracts.size (h : Retracts k Γ p q) : q.size ≤ p.size := by
  obtain ⟨J,L,e,_⟩ := h
  have g := (rank_mul_le_left L J).trans (rank_le_card_width L)
  rw [e,rank_one] at g
  exact g

theorem Encoding.retracts {P : Sq p.ι} (h : Encoding k Γ p q P) : Retracts k Γ p q :=
  ⟨h.J,h.L,h.left,h.put,h.read⟩

theorem Encoding.rank {P : Sq p.ι} (h : Encoding k Γ p q P) : q.size = P.rank := by
  have s : h.L * P * h.J = 1 := by
    simp only [← h.image,← Matrix.mul_assoc,h.left,Matrix.one_mul]
  apply le_antisymm
  · have g := (rank_mul_le_left _ h.J).trans (rank_mul_le_right h.L P)
    rw [s,rank_one] at g
    exact g
  rw [← h.image]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width h.J)

theorem Retracts.cover (h : Retracts k Γ p q) (a : Atlas k Γ Γ p ps)
    {P : Sq q.ι} (u : ConeMap k Γ q.wire q.wire P) (e : IsIdempotentElem P) (n : P ≠ 0) :
    ∃ r ∈ ps, Nonempty (Encoding k Γ q r P) := by
  obtain ⟨J,L,g,x,y⟩ := h
  let Q := J * P * L
  have d : L * Q * J = P := by
    simp only [Q,Matrix.mul_assoc,← Matrix.mul_assoc L J,g,Matrix.one_mul,Matrix.mul_one]
  have z : IsIdempotentElem Q := by
    unfold IsIdempotentElem
    simp only [Q,Matrix.mul_assoc,← Matrix.mul_assoc L J,g,Matrix.one_mul,
      ← Matrix.mul_assoc P P,e.eq]
  have t : Q ≠ 0 := by
    intro w
    apply n
    rw [← d,w,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨r,m,⟨b⟩⟩ := a.covers Q ((x.mul u).mul y) z t
  refine ⟨r,m,⟨L * b.J,b.L * J,?_,?_,y.mul b.put,b.read.mul x⟩⟩
  · have s : J * L * Q = Q := by
      rw [show Q = J*P*L from rfl,Matrix.mul_assoc J L,← Matrix.mul_assoc L,
        ← Matrix.mul_assoc L J,g,Matrix.one_mul,Matrix.mul_assoc]
    have w : J * L * b.J = b.J := by
      rw [← b.image,← Matrix.mul_assoc] at s
      have f := congrArg (· * b.J) s
      simpa only [Matrix.mul_assoc,b.left,Matrix.mul_one] using f
    rw [Matrix.mul_assoc,← Matrix.mul_assoc J,w,b.left]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc L b.J,b.image,d]

theorem FutureAtlas.later (h : FutureAtlas k Γ p ps) (e : Passage k Γ Δ) :
    FutureAtlas k Δ p ps :=
  ⟨fun z hz => e.identity (h.ready z hz),h.sizes,fun z hz => (h.parts z hz).move e,
    fun f => h.future (e.trans f)⟩

def below (ps : List Port) (q : Port) := ps.filter fun r => r.size ≤ q.size

theorem mem_below : r ∈ below ps q ↔ r ∈ ps ∧ r.size ≤ q.size := by simp [below]

theorem FutureAtlas.descend (h : FutureAtlas k Γ p ps) (e : Passage k Γ Δ)
    (g : Retracts k Δ p q) : Atlas k Δ Δ q (below ps q) := by
  refine ⟨.start e.reach.over,fun z hz => e.identity (h.ready z (mem_below.mp hz).1),
    fun z hz => (mem_below.mp hz).2,?_⟩
  intro P u z w
  obtain ⟨r,m,⟨b⟩⟩ := g.cover (h.future e) u z w
  exact ⟨r,mem_below.mpr ⟨m,b.retracts.size⟩,⟨b⟩⟩

end Holant.Tower

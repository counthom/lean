import Holant.GraphTagged

/-! # The physical hypotheses on a labelled network -/

noncomputable section
namespace Holant.Layout
open Classical Replica

variable {Γ : Menu} {k : Subfield ℂ} {I A : Type}

theorem live_ports (a : Bundle A) : Live Γ a ↔
    ∀ z ∈ portsOf a, Γ.uses z.1.ι z.1.name := by
  induction a with
  | empty => simp [Live,Bundle.uses,portsOf,ports]
  | atom I n s =>
    constructor
    · intro l z hz
      have e : z = (⟨I,n⟩,s) := Multiset.mem_singleton.mp hz
      rw [e]
      exact l I n ⟨rfl,rfl⟩
    intro l J m h
    obtain ⟨rfl,rfl⟩ := h
    exact l _ (Multiset.mem_singleton_self _)
  | pair a b ha hb =>
    rw [ports_pair]
    constructor
    · intro l z hz
      rcases Multiset.mem_add.mp hz with h|h
      · exact ha.mp l.left z h
      exact hb.mp l.right z h
    intro l
    exact (ha.mpr fun z hz => l z (Multiset.mem_add.mpr (.inl hz))).pair
      (hb.mpr fun z hz => l z (Multiset.mem_add.mpr (.inr hz)))

theorem Packing.live [Fintype I] {W : I → Type} {w : ∀ i, Bundle (W i)}
    (p : Packing w) (h : ∀ i, Live Γ (w i)) : Live Γ p.slots := by
  rw [live_ports,p.ports]
  suffices ∀ s : Finset I, ∀ z ∈ ∑ i ∈ s, portsOf (w i), Γ.uses z.1.ι z.1.name from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s e ih =>
    rw [Finset.sum_insert e]
    intro z hz
    rcases Multiset.mem_add.mp hz with hz|hz
    · exact (live_ports _).mp (h i) z hz
    exact ih z hz

namespace Network
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}

/-- The vertex families are joint points of physical diagram cones.
Slots are signed and distinct as incidences. -/
structure Family (k : Subfield ℂ) (Γ : Menu) (R : E → Edge) (N : X → Node R)
    (x : Data R N) : Prop where
  residual : ∀ e, ResidualData k Γ (R e).port.wire (R e).sectors
  alphabet : ∀ i, Alphabet k Γ (N i).label.wire
  available : ∀ i, Joint k Γ (N i).label.wire (physical R N i) (original R N x i)
  distinct : Function.Injective (address R N)

variable {x : Data R N}

theorem Family.live (h : Family k Γ R N x) (i : X) (j : (N i).I) :
    Live Γ (physical R N i j) := by
  obtain ⟨_,_,u⟩ := (h.residual ((N i).edge j)).shown
  have l := (live_draw u).right.left
  unfold physical
  cases (N i).sign j
  · exact l.dual
  exact l

theorem Family.source (h : Family k Γ R N x) {p : TagMap}
    (l : ∀ e, p.lower (large R N e) = (R e).port.wire)
    (m : ∀ i, p.lower (Network.alphabet R N i) = (N i).label.wire) :
    Vertex.Source k Γ p (vertices R N) x := by
  have e (i : X) : physical R N i = fun j => p.lower (boundary R N i j) := by
    funext j
    rw [physical,boundary,lower_side,l]
  constructor
  · intro i
    change Alphabet _ _ (p.lower (Network.alphabet R N i))
    rw [m]; exact h.alphabet i
  · intro i
    have r := h.live i
    rw [e i] at r
    exact ((panel R N i).lower p).live r
  intro i
  have hv := h.available i
  rw [e i,← m i] at hv
  have hm := hv.read ((panel R N i).lower p)
  apply hm.same
  intro t u
  exact congrFun (physical_eq R N x i t).symm u

end Network
end Holant.Layout

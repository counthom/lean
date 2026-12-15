import Holant.AtomTrace

/-!
# A common family of walks for all choices of the labels

The walks are represented by one projected name per shift orbit,
chosen before the labels. Each assignment retains precisely the active
walks and supplies the sectors used for reading their pair matrices.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {a : Analysis k' R N y} {n : ℕ}

namespace Analysis
variable (h : a.Stable n) (t : Valid a.closed y)

def Occurs (c : Cycles (routes h).perm) : Prop :=
  ∃ d : a.Darts n, Present t.val d ∧ cycle (routes h).perm ((routes h).name d) = c

abbrev ActiveWalks := {u : (routes h).Name // u ∈ origins h ∧
  (routes h).oriented (cycle (routes h).perm u) ∧ Occurs h t (cycle (routes h).perm u)}

def identify (p : firstSpots h t) : ActiveWalks h t :=
  ⟨project p.val,(mem_first _).mp p.property,incoming_forward p.val,
    incoming p.val,incoming_present p.val,rfl⟩

theorem identifies : Function.Bijective (identify h t) := by
  constructor
  · intro p q e
    exact Subtype.ext (project_inj (congrArg Subtype.val e))
  rintro ⟨u,hu,ho,ha⟩
  have he := (assignment h t.val t.property (cycle (routes h).perm u)).resolve_left
    (not_not.mpr ha)
  obtain ⟨d,⟨hd,hdu⟩,_⟩ := he u rfl
  obtain ⟨i,p,rfl⟩ := a.locate t d hd
  subst u
  let z : Spots h t := ⟨i,⟨p,(mem_starts h p).mpr ho⟩⟩
  exact ⟨⟨z,(mem_first _).mpr hu⟩,Subtype.ext rfl⟩

def walks : firstSpots h t ≃ ActiveWalks h t := Equiv.ofBijective _ (identifies h t)

def walkValue (w : ActiveWalks h t) := loopTrace ((walks h t).symm w).val

def formula := (∏ i, scalar h (t.val i)) * ∏ w : ActiveWalks h t, walkValue h t w

theorem formula_eq : numerical y (selected t.val) = formula h t := by
  rw [trace_formula h t,formula,← (walks h t).prod_comp]
  simp only [walkValue,Equiv.symm_apply_apply]
  rfl

end Analysis

open Analysis

/-- The value of every label assignment, including arbitrary weighted
sums. All walks and factor tables are shared between the assignments. -/
def CircuitFormula (m : Minimum k k' Γ R N x y) (c : Closed R N) (s : Regular y) : Prop :=
  ∃ (n : ℕ) (h : (⟨k,Γ,x,m,s,c⟩ : Analysis k' R N y).Stable n),
    (∀ u, ¬c.Admissible y u → value x u = 0) ∧
    (∀ t : Valid c y, value x (selected t.val) = formula h t) ∧
    (∀ w : Choice N → ℂ, ∑ u, w u * value x u =
      ∑ t : Valid c y, w (selected t.val) * formula h t) ∧
    (∑ z : Cycles (routes h).perm, Function.minimalPeriod (routes h).perm z.out) ≤
      ∑ r : Root R, Nat.log 2 (Fintype.card (Space r))

theorem Minimum.circuits (m : Minimum k k' Γ R N x y) (c : Closed R N) (s : Regular y) :
    CircuitFormula m c s := by
  let a : Analysis k' R N y := ⟨k,Γ,x,m,s,c⟩
  obtain ⟨n,h⟩ := a.stabilizes
  refine ⟨n,h,m.zero c,fun t => (m.value c _).symm.trans (formula_eq h t),?_,period_budget h⟩
  intro w
  rw [m.sum c w]
  exact Finset.sum_congr rfl fun t _ => congrArg (_ * ·) (formula_eq h t)

/-- Fullness on every sector supplies the formula even at a vanishing vertex. -/
theorem Family.circuits [IsAlgClosed k] [ConjField k] (g : Family k Γ R N x)
    (hg : Γ.over k) (hq : NoQ k Γ) (f : FullCuts x) (c : Closed R N) :
    ∃ (y : Data R N) (m : Minimum k ⊤ Γ R N x y) (s : Supported y),
      CircuitFormula m c s.regular := by
  obtain ⟨y,m⟩ := g.minimum hg hq ⊤
  exact ⟨y,m,m.full f,m.circuits c (m.full f).regular⟩

/-- No return hypothesis is needed on wires with only line sectors.
The alternative is witnessed by an actual zero vertex at the minimum. -/
def Evaluation (m : Minimum k k' Γ R N x y) (c : Closed R N) : Prop :=
  ((∃ i, IsEmpty (Active y i)) ∧ ∀ u, value x u = 0) ∨ ∃ s, CircuitFormula m c s

theorem Family.ordinary [IsAlgClosed k] [ConjField k] (g : Family k Γ R N x)
    (hg : Γ.over k) (hq : NoQ k Γ) (f : OrdinaryCuts x) (c : Closed R N) :
    ∃ (y : Data R N) (m : Minimum k ⊤ Γ R N x y), Evaluation m c := by
  obtain ⟨y,m⟩ := g.minimum hg hq ⊤
  refine ⟨y,m,?_⟩
  by_cases u : ∀ i, Nonempty (Active y i)
  · exact Or.inr ⟨_,m.circuits c (m.regular f u)⟩
  obtain ⟨i,h⟩ := not_forall.mp u
  exact Or.inl ⟨⟨i,not_nonempty_iff.mp h⟩,fun v => m.zero c v
    (fun hv => h ⟨⟨v i,hv.2 i⟩⟩)⟩

end Holant.Layout.Network

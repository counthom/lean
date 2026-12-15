import Holant.PathParts

/-!
# Each branching step refines the transported algebra

The whole far side is the old algebra by injectivity at the join.
The slot theorem computes its size as the product over the new exits.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual Measurement

variable {J P A D : Type} [DecidableEq J] [Fintype J] {V : J → Type}
    [Fintype P] [DecidableEq P] [Nonempty P] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]

omit [∀ j, DecidableEq (V j)] in
theorem far_split {M : Matrix P (∀ i, Join.At A V i) ℂ} [Fintype A] [DecidableEq A]
    (h : SlotTests M) (u : IsUnit (M*Mᴴ)) :
    Split (Through M (Join.far J)) (fun j => ToSlot M (some j)) := by
  obtain ⟨B,e,d,n,T,t,_⟩ := h.decomposition u
  have ha := h.build u t (Join.far J)
  refine ⟨fun j => ⟨B (some j),e _,d _,n _,T _,t (some j)⟩,?_,?_,?_⟩
  · intro j X hx
    obtain ⟨Y,rfl⟩ := ((t (some j)).image _).mp hx
    exact ha.inside (some j) (by simp [Join.far]) Y
  · intro i j hne X Y hx hy
    obtain ⟨U,rfl⟩ := ((t (some i)).image _).mp hx
    obtain ⟨W,rfl⟩ := ((t (some j)).image _).mp hy
    exact ha.commute (some i) (by simp [Join.far]) (some j) (by simp [Join.far])
      (by simpa) U W
  · conv_rhs => rw [degree,ha.size,Join.prod_far,pow_two,Nat.sqrt_eq]
    exact Finset.prod_congr rfl fun j _ => degree_eq (t (some j))

abbrev Link (P D : Type) := Sq P → Sq D → Prop

def Link.domain (F : Link P D) (X : Sq P) := ∃ Y, F X Y
def Link.comp {B : Type} (F : Link P D) (G : Link D B) : Link P B :=
  fun X Y => ∃ K, F X K ∧ G K Y

variable {k : Subfield ℂ} {Γ : Menu} {p q : Point} {b : J → Point}
  {l : Line k Γ p q} {c : Branch k Γ q b} {s : p.S} {r : q.S}

def Line.Entry.link (x : l.Entry s r) : Link (p.V s) (q.V r) := Join.Carries x.L
def moveRight {K : Type} [DecidableEq K] [Fintype K] {W : K → Type} [∀ i, Fintype (W i)]
    [Fintype D] (R : Matrix (∀ l, W l) D ℂ) (i : K) : Link D (W i) := Join.Carries (turn Rᵀ i)

def Branch.Entry.link (y : c.Entry r) (j : J) : Link (q.V r) ((b j).V (y.mark j)) :=
  moveRight y.R j

variable (x : l.Entry s r) (y : c.Entry r)

theorem link_step (j : J) : (x.step y j).link = Join.Carries (turn (row x y) (some j)) := by rfl

theorem composition (j : J) : (x.step y j).link = x.link.comp (y.link j) := by
  rw [link_step]
  unfold Line.Entry.link Branch.Entry.link moveRight row Link.comp
  funext X Y
  exact propext (through x.right y.full j X Y)

theorem root_domain : x.link.domain = Through (row x y) (Join.far J) := by
  funext X
  exact propext (Join.whole x.right y.full X).symm

theorem next_domain (j : J) : (x.step y j).link.domain = ToSlot (row x y) (some j) := by
  rw [link_step]
  funext X
  exact propext (turn_reaches (row x y) (some j) X)

variable (h : SlotControl k Γ p.w p.E) (u : l.Covers) (v : c.Covers)
include h u v

theorem split : Split x.link.domain (fun j => (x.step y j).link.domain) := by
  simp_rw [root_domain x y,next_domain x y]
  exact far_split (partitions x y h u v) (unit x y)

theorem independent {r' : q.S} (x' : l.Entry s r') (y' : c.Entry r') (j : J) :
    (x.step y j).link.domain = (x'.step y' j).link.domain := by
  rw [next_domain,next_domain,same x y h u v x' y' j]

end Holant.Layout.Path

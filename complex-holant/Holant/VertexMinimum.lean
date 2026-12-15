import Holant.VertexMenu

/-!
# A simultaneous tagged minimum by separating the sector spaces
-/

open Matrix
noncomputable section
namespace Holant.Layout.Vertex
open Classical Replica

variable {X : Type} [Fintype X] {P : X → Vertex} {k k' : Subfield ℂ}
  {Γ : Menu} {p : TagMap} {x y : Data P} {T : Change → Prop}

/-- Only the original joint family is required to be in the physical
cone. Arbitrary individual words cannot be pasted into a new family. -/
structure Source (k : Subfield ℂ) (Γ : Menu) (p : TagMap) (P : X → Vertex) (x : Data P) :
    Prop where
  alphabet : ∀ i, Alphabet k Γ (p.lower (P i).label)
  live : ∀ i, Live Γ (p.lower (P i).actual)
  joint : ∀ i, Slices k Γ (p.lower (P i).label) (p.lower (P i).actual) (physical P x i)

def Fits (P : X → Vertex) (T : Change → Prop) :=
  ∀ g : Change, ∃ f : Change, T f ∧ (∀ i, f.matrix (P i).label = 1) ∧
    ∀ i t, f.matrix (P i).actual * (P i).L t * g.matrix ((P i).small t) = (P i).J t

def Reads (P : X → Vertex) :=
  ∀ M : ArrayM, ∃ N : ArrayM, ∀ i t,
    restrictGate ((P i).L t) (localSum M (P i).actual) = localSum N ((P i).small t)

theorem Source.models (s : Source k Γ p P x) (h : Fits P T) (g : Change) :
    ∃ f, Models k Γ p (system P (actOn (wire P) x g)) f ∧ T f := by
  obtain ⟨f,r,e,l⟩ := h g
  refine ⟨f,Models.append ?_ (extras_model s.alphabet e),r⟩
  apply Models.of_names
  intro t ht
  obtain ⟨i,rfl⟩ := mem_listed.mp ht
  have ha := live_draw ((s.alphabet i).copy true true true)
  have hz : Live Γ (p.lower (P i).label) := ha.left
  have he (t : (P i).Z) :
      f.run (P i).actual (packed P (actOn (wire P) x g) i t) = physical P x i t := by
    rw [f.run_eq,packed,actOn,g.run_eq,mulVec_mulVec,mulVec_mulVec,wire,Matrix.mul_assoc,← Matrix.mul_assoc,l]
    rfl
  simp only [labelled,tab,ends,TagMap.pair,TagMap.dual]
  refine ⟨(s.live i).pair (hz.pair hz.dual),?_⟩
  rw [label_run f (P i).label (P i).actual _ (e i)]
  simp_rw [he]
  exact pair_slices (s.joint i) (copies_of_alphabet (s.alphabet i))

theorem balanced (r : Reads P) (h : ∀ N, ∑ z, moment N (tab (wire P z) (y z)) = 0) :
    BalancedList (tables P y) := by
  apply balanced_iff.mpr
  intro M
  obtain ⟨N,e⟩ := r M
  rw [tables,total_listed,← h N,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [label_moment]
  exact Finset.sum_congr rfl fun t _ => moment_lift M N (y ⟨i,t⟩) _ (e i t)

structure Target (k k' : Subfield ℂ) (Γ : Menu) (p : TagMap) (P : X → Vertex)
    (T : Change → Prop) (x y : Data P) : Prop where
  orbit : InOrbit (wire P) x y
  balanced : BalancedList (tables P y)
  stable : StableCones k' (system P y)
  limit : TagLimit k Γ p (system P y) (initial (system P y)) T
  separate : ∀ M, ∑ z, moment M (tab (wire P z) (y z)) = 0

theorem Source.minimum (s : Source k Γ p P x) (f : Fits P T) (r : Reads P)
    (t : ∀ y, Tagged (tables P y)) (k' : Subfield ℂ) :
    ∃ y, Target k k' Γ p P T x y := by
  obtain ⟨y,h,e⟩ := indexed_minimum (wire P) x
  have b := balanced (y := y) r e
  refine ⟨y,h,b,stable (t y) b,(parametric P).limit h ?_,e⟩
  rintro _ ⟨g,rfl⟩
  exact s.models f g

end Holant.Layout.Vertex

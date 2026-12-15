import Holant.FixedLabels

/-!
# From a list of separate words to one table per vertex
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica

/-- A vertex stores one small space per word, the common physical
boundary, and the incoming frames in physical and minimum coordinates. -/
structure Vertex where
  Z : Type
  [zf : Fintype Z]
  [zd : DecidableEq Z]
  label : Bundle Z
  A : Type
  [af : Fintype A]
  actual : Bundle A
  B : Z → Type
  [bf : ∀ t, Fintype (B t)]
  small : ∀ t, Bundle (B t)
  L : ∀ t, Matrix A (B t) ℂ
  J : ∀ t, Matrix A (B t) ℂ

attribute [instance] Vertex.zf Vertex.zd Vertex.af Vertex.bf

namespace Vertex
variable {X : Type} (P : X → Vertex)

abbrev Keys := Σ i, (P i).Z
abbrev Space (z : Keys P) := (P z.1).B z.2
abbrev Data := Tensors (Space P)
abbrev wire (z : Keys P) := (P z.1).small z.2

def physical (x : Data P) (i : X) (t : (P i).Z) := (P i).J t *ᵥ x ⟨i,t⟩
def packed (x : Data P) (i : X) (t : (P i).Z) := (P i).L t *ᵥ x ⟨i,t⟩

variable [Fintype X]

def tables (x : Data P) : Menu :=
  listed fun i => labelled (P i).label (P i).actual (packed P x i)

def extras : Menu := (Finset.univ : Finset X).toList.flatMap fun i => fixedLabels (P i).label
def system (x : Data P) : Menu := tables P x ++ extras P

variable {P} {k : Subfield ℂ} {Γ : Menu} {p : TagMap} {g : Change}

theorem mem_extras {t : Table} : t ∈ extras P ↔ ∃ i, t ∈ fixedLabels (P i).label := by
  simp [extras]

theorem labels (x : Data P) (i : X) : Alphabet k (system P x) (P i).label :=
  fixed_alphabet (fun _ ht => List.mem_append_right _ (mem_extras.mpr ⟨i,ht⟩))

theorem slices (x : Data P) (i : X) :
    Slices k (system P x) (P i).label (P i).actual (packed P x i) :=
  label_slices (Replica.actual (.named (List.mem_append_left _ (mem_listed.mpr ⟨i,rfl⟩))))
    (copies_of_alphabet (labels x i))

theorem stable {x : Data P} (t : Tagged (tables P x)) (h : BalancedList (tables P x)) :
    StableCones k (system P x) := by
  apply NamedAdjoints.stable
  apply NamedAdjoints.append ((t.all h).names k)
  intro r hr
  obtain ⟨i,hi⟩ := mem_extras.mp hr
  exact (fixed_adjoints _ k r hi).enlarge (fun _ hl => mem_extras.mpr ⟨i,hl⟩)

theorem extras_model (a : ∀ i, Alphabet k Γ (p.lower (P i).label))
    (e : ∀ i, g.matrix (P i).label = 1) : Models k Γ p (extras P) g := by
  constructor
  · intro r hr
    obtain ⟨i,hi⟩ := mem_extras.mp hr
    exact (fixed_model (a i) (e i)).named _ hi
  rintro I _ _ _ n b ⟨r,hr,u⟩
  obtain ⟨i,hi⟩ := mem_extras.mp hr
  exact (fixed_model (a i) (e i)).wire n b ⟨r,hi,u⟩

theorem parametric (P : X → Vertex) : Parametric cells (system P) := by
  apply Parametric.append
  intro x r hr
  obtain ⟨i,rfl⟩ := mem_listed.mp hr
  refine ⟨fun y => labelPair (packed P y i),rfl,?_,fun y => mem_listed.mpr ⟨i,rfl⟩⟩
  rintro ⟨a,t,u⟩
  change PolyFn cells (fun y : Data P => if t = u then packed P y i t a else 0)
  by_cases h : t = u
  · simp only [h,ite_true,packed,mulVec,dotProduct]
    exact PolyFn.sum fun j => (PolyFn.const _ _).mul (PolyFn.var (cells (U := Space P)) ⟨⟨i,t⟩,j⟩)
  simp only [h,ite_false]
  exact PolyFn.const _ _

end Vertex
end Holant.Layout

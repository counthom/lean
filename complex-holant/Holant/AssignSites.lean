import Holant.SectorChanges

/-!
# Assigning fresh types to edges, vertices and edge sectors

An assignment can carry whole bundles back to the physical system,
put a prescribed change on each edge, or specify an observable.
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica

variable {X : Type} {W : X → Type} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]

def number [Fintype X] (x : X) := (Fintype.equivFin X x).val
theorem number_inj [Fintype X] : Function.Injective (number (X := X)) :=
  fun _ _ h => (Fintype.equivFin X).injective (Fin.ext h)

def fresh (W : X → Type) [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    [Fintype X] (i : X) : Bundle (W i) := .atom _ (number i) true

theorem assign {C : Site → Type*} (d : ∀ t, C t)
    {s : X → Site} (e : Function.Injective s) (v : ∀ i, C (s i)) :
    ∃ f : ∀ t, C t, ∀ i, f (s i) = v i := by
  have he (t : Site) : ∃ z : C t, ∀ i (h : s i = t), h ▸ v i = z := by
    by_cases h : ∃ i, s i = t
    · obtain ⟨i,rfl⟩ := h
      refine ⟨v i,fun j g => ?_⟩
      obtain rfl := e g
      rfl
    exact ⟨d t,fun i g => False.elim (h ⟨i,g⟩)⟩
  choose f hf using he
  exact ⟨f,fun i => (hf _ i rfl).symm⟩

variable [Fintype X]

def namedSite (W : X → Type) [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] (i : X) : Site :=
  ⟨W i,number i⟩

theorem distinct : Function.Injective (namedSite W) :=
  fun _ _ h => number_inj (congrArg Site.name h)

theorem assign_bundles (v : ∀ i, Bundle (W i)) :
    ∃ p : TagMap, ∀ i, p.lower (fresh W i) = v i := by
  obtain ⟨f,h⟩ := assign (C := fun t => Bundle t.ι)
    (fun t => .atom _ t.name true) (distinct (W := W)) v
  exact ⟨⟨f⟩,h⟩

theorem assign_test (v : ∀ i, Sq (W i)) :
    ∃ f : ArrayM, ∀ i, localSum f (fresh W i) = v i :=
  assign (C := fun t => Sq t.ι) (fun _ => 0) (distinct (W := W)) v

structure DualPair (s : Site) where
  read : Bool → Sq s.ι
  adj : (read true)ᵀ * read false = 1

variable [∀ i, DecidableEq (W i)]

theorem assign_matrices (M N : ∀ i, Sq (W i)) (h : ∀ i, N i * M i = 1) :
    ∃ f : Change, (∀ i, f.matrix (fresh W i) = M i) ∧
      ∀ i, f.matrix (fresh W i).dual = (N i)ᵀ := by
  let v (i : X) : DualPair (namedSite W i) := {
    read := fun b => if b then M i else (N i)ᵀ
    adj := Change.switch_pair (M i) (N i)ᵀ _ _ _ _ (by rw [← transpose_mul,h,transpose_one]) }
  obtain ⟨f,e⟩ := assign (C := DualPair)
    (fun _ => ⟨fun _ => 1,by rw [transpose_one,Matrix.one_mul]⟩) (distinct (W := W)) v
  let g := Change.both (fun t => (f t).read) (fun t => (f t).adj)
  have he (i : X) (b : Bool) : g.atSlot (W i) (number i) b = (v i).read b := by
    unfold g
    rw [Change.both_apply]
    exact congrArg (fun x : DualPair (namedSite W i) => x.read b) (e i)
  exact ⟨g,fun i => he i true,fun i => he i false⟩

end Holant.Layout

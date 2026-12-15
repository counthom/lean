import Holant.SlotLists
import Holant.ResidualSite

/-!
# Realizing dependent lists of physical slots

A packing chooses parentheses and an enumeration of a finite index
type. The multiset condition makes this choice immaterial to the cone.
-/

noncomputable section
namespace Holant.Layout
open Classical Residual

variable {I X : Type} [Fintype I] {W : I → Type} {w : ∀ i, Bundle (W i)}

structure Packing {I : Type} [Fintype I] {W : I → Type} (w : ∀ i, Bundle (W i)) where
  ι : Type
  slots : Bundle ι
  place : (∀ i, W i) ≃ ι
  law : ∀ {X : Type} (f : X → ∀ i, W i),
    marks slots (fun x => place (f x)) = ∑ i, marks (w i) (fun x => f x i)

namespace Packing

instance (p : Packing w) : Fintype p.ι := @Fintype.ofFinite _ p.slots.finite
instance (p : Packing w) : Nonempty p.ι := p.slots.nonempty
instance (p : Packing w) : DecidableEq p.ι := Classical.typeDecidableEq _

theorem exists_packing (I : Type) [Fintype I] (W : I → Type) (w : ∀ i, Bundle (W i)) :
    Nonempty (Packing w) := by
  refine Fintype.induction_empty_option (P := fun J => ∀ (T : J → Type) (v : ∀ i, Bundle (T i)),
    Nonempty (Packing v)) (fun J I f e ih W w => ?_) (fun W w => ?_) (fun J f ih W w => ?_) I W w
  · let := Fintype.ofEquiv _ e.symm
    obtain ⟨p⟩ := ih (fun j => W (e j)) (fun j => w (e j))
    refine ⟨⟨p.ι,p.slots,(Equiv.piCongrLeft W e).symm.trans p.place,?_⟩⟩
    intro X f
    change marks p.slots (fun x => p.place (fun j => f x (e j))) = _
    rw [p.law]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · have : Unique (∀ i, W i) := ⟨⟨fun i => nomatch i⟩,fun _ => funext fun i => nomatch i⟩
    exact ⟨⟨Unit,.empty,Equiv.ofUnique _ _,by intro _ _; simp [marks]⟩⟩
  · obtain ⟨p⟩ := ih (fun j => W (some j)) (fun j => w (some j))
    refine ⟨⟨W none × p.ι,w none ⊙ₕ p.slots,
      Equiv.piOptionEquivProd.trans ((Equiv.refl _).prodCongr p.place),?_⟩⟩
    intro X f
    rw [Fintype.sum_option]
    exact congrArg (marks (w none) (fun x => f x none) + ·)
      (p.law (fun x j => f x (some j)))

def choose (w : ∀ i, Bundle (W i)) : Packing w :=
  Classical.choice (exists_packing I W w)

theorem change (p q : Packing w) :
    p.slots.Perm q.slots (p.place.symm.trans q.place) := by
  obtain ⟨e,he,h⟩ := match_marks ((p.law id).trans (q.law id).symm)
  have heq : e = p.place.symm.trans q.place := by
    ext x
    obtain ⟨y,rfl⟩ := p.place.surjective x
    simpa using h y
  rwa [← heq]

end Packing

@[to_additive]
theorem prod_others [DecidableEq I] {M : Type*} [CommMonoid M] (f : I → M) (i : I) :
    (∏ j, f j) = f i * ∏ j : Neighbour i, f j.val := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j = i)]
  apply congrArg₂ (· * ·) _ rfl
  · let : Fintype {j // j = i} := Subtype.fintype (fun j => j = i)
    rw [Fintype.prod_eq_single ⟨i,rfl⟩]
    intro j h
    exact (h (Subtype.ext j.property)).elim


@[to_additive]
theorem prod_split [DecidableEq I] {M : Type*} [CommMonoid M] (f : I → M) {i : I}
    {s : Finset I} (h : i ∉ s) :
    (∏ j, f j) = (f i * ∏ j : s, f j.val) * ∏ j : {j // j ∉ insert i s}, f j.val := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ insert i s),
    ← Finset.prod_subtype (insert i s) (fun _ => Iff.rfl),Finset.prod_insert h,
    Finset.prod_subtype s (fun _ => Iff.rfl)]

end Holant.Layout

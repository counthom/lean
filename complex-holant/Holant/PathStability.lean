import Holant.PathSizes

/-!
# Stabilization without a separate recurrence assumption

Nontrivial projected strings are the factors. A simultaneous bound follows
from the product formula. Beyond stabilization the algebra itself persists.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual Measurement

variable {P : Type} [Fintype P] [DecidableEq P]
  {H K : Actions P}

theorem Simple.span (h : Simple H) :
    {X | H X} = (Submodule.span ℂ {X | H X} : Set (Sq P)) := by
  obtain ⟨E,e,d,n,T,h⟩ := h
  have he : {X | H X} = (LinearMap.range T.repr : Set (Sq P)) := Set.ext h.image
  rw [he,Submodule.span_eq]

theorem Simple.square (h : Simple H) :
    Module.finrank ℂ (Submodule.span ℂ {X | H X}) = degree H ^ 2 := by
  obtain ⟨E,e,d,n,T,h⟩ := h
  rw [degree_eq h,Builds.span_image T h.image]

theorem Simple.equal (h : Simple H) (k : Simple K) (e : ∀ X, H X → K X)
    (a : degree H = degree K) : H = K := by
  have eq : Submodule.span ℂ {X | H X} = Submodule.span ℂ {X | K X} :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono fun x => e x)
      (by rw [h.square,k.square,a])
  exact congrArg (fun s : Set (Sq P) => s) (h.span.trans ((congrArg SetLike.coe eq).trans k.span.symm))

theorem Simple.one [Nonempty P] (h : Simple H) (e : degree H = 1) : H = scalars :=
  (simple_scalars.equal h (by rintro _ ⟨z,rfl⟩; exact h.scalar z) (degree_scalars.trans e.symm)).symm

namespace System

variable {k : Subfield ℂ} {Γ : Menu} {D : Type} (g : System k Γ D)

abbrev Root := Σ i, g.S i

variable [Fintype D]

def tree : HalfTrees g.Root D where
  dim x := Fintype.card (g.V x.1 x.2)
  F x := g.Part x.1 x.2
  finite _ _ := inferInstance
  size x _ y := g.size x.1 x.2 y.val
  large _ _ y := y.property
  total x := g.part_total x.1 x.2
  truncate x _ := g.parent x.1 x.2
  split x n y := by
    have he := g.part_split x.1 x.2 y
    rw [Finset.prod_filter] at he ⊢
    refine Eq.trans ?_ he
    apply Finset.prod_congr rfl
    intro u _
    by_cases h : g.parent x.1 x.2 u = y <;> simp [h]
  label _ _ := Subtype.val
  separate _ _ := Subtype.val_injective
  keeps _ _ _ _ := rfl

theorem stable : ∃ n, ∀ m ≥ n, g.tree.fixed m := g.tree.stabilize

def part (x : g.Root) {n : ℕ} (y : g.tree.F x n) :=
  g.alg x.1 x.2 (List.ofFn (g.tree.label x n y))

variable {g}

theorem part_parent (x : g.Root) {n : ℕ} (y : g.tree.F x (n+1)) (X)
    (h : g.part x y X) : g.part x (g.tree.truncate x n y) X := by
  unfold part at *
  rw [List.ofFn_succ',List.concat_eq_append] at h
  exact (g.branching x.1 x.2 _).sub _ _ h

theorem fixed_part {n : ℕ} (h : g.tree.fixed n) (x : g.Root) (y : g.tree.F x (n+1)) :
    g.part x y = g.part x (g.tree.truncate x n y) :=
  (g.simple _ _ _).equal (g.simple _ _ _) (part_parent x y) (g.tree.same_size h x y)

end System
end Holant.Layout.Path

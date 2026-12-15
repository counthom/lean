import Holant.ClassicalMatrices

/-!
# Support of the four-slot component through equality

Pair a matrix with an independently varying member of the conjugate
transpose family. Only the two output slots need to be retained. At
equality the resulting matrix is identity. Specialization to the
conjugate transpose gives row norms, and applying it on the reversed
family gives column norms.
-/

open Matrix
open scoped ComplexOrder
noncomputable section
namespace Holant.Replica
open Classical Words

variable {A : Type} [Fintype A] [DecidableEq A] {k : Subfield ℂ} {Γ : Menu} {a : Bundle A}
  {S : Set (Sq (A × A))}

def pairedRead (X Y : Sq (A × A)) : Sq A :=
  Matrix.of fun i j => (X * Y) (i,j) (i,j)

def equalGate (A : Type) [DecidableEq A] := diagonal (flat (1 : Sq A))

theorem equalGate_self (A : Type) [DecidableEq A] : (equalGate A)ᴴ = equalGate A := by
  ext ⟨i,j⟩ ⟨l,m⟩
  simp [equalGate,diagonal_apply,flat,one_apply,eq_comm]
  split_ifs <;> simp_all
  grind

theorem paired_equal (A : Type) [Fintype A] [DecidableEq A] :
    pairedRead (equalGate A) (equalGate A) = 1 := by
  ext i j
  simp [pairedRead,equalGate,flat,one_apply]

structure ThroughEquality (k : Subfield ℂ) (Γ : Menu) (a : Bundle A)
    (S : Set (Sq (A × A))) : Prop where
  prime : PrimeSet entries S
  base : equalGate A ∈ S
  gates : ∀ X ∈ S, ConeMap k Γ (a ⊙ₕ a) (a ⊙ₕ a) X

namespace ThroughEquality

theorem reverse (h : ThroughEquality k Γ a S) (hc : CopyCone k Γ a) :
    ThroughEquality k Γ a ((fun X => Xᴴ) '' S) := by
  refine ⟨h.prime.conjugate _ Prod.swap (fun _ _ => rfl),⟨_,h.base,equalGate_self A⟩,?_⟩
  rintro _ ⟨X,hx,rfl⟩
  exact (hc.pair hc).adjoint (h.gates _ hx)

theorem read (h : ThroughEquality k Γ a S) (hc : CopyCone k Γ a)
    {X : Sq (A × A)} (hx : X ∈ S) : pairedRead X Xᴴ ∈ Neutral k Γ a := by
  have g := h.reverse hc
  have hp := h.prime.product (F := pairedRead) (e := entries) g.prime
    (fun Y i => poly_right Y (i,i)) (fun X i => poly_left X (i,i))
  refine Neutral.subset hp ⟨_,h.base,_,g.base,paired_equal A⟩ ?_
    ⟨_,hx,_,Set.mem_image_of_mem _ hx,rfl⟩
  rintro _ ⟨X,hx,Y,hy,rfl⟩
  have hh := (hc.pair hc).read ((h.gates X hx).mul (g.gates Y hy))
  exact hc.gate (X := pairedRead X Y) (hh.same (fun _ => rfl))

theorem row (h : ThroughEquality k Γ a S) (hc : CopyCone k Γ a)
    {X : Sq (A × A)} (hx : X ∈ S) (i j : A × A) (hn : X i j ≠ 0) :
    links k Γ a i.1 i.2 := by
  refine ⟨_,h.read hc hx,?_⟩
  change (X*Xᴴ) i i ≠ 0
  rw [Matrix.mul_apply]
  have hp (s : A × A) : 0 ≤ X i s * Xᴴ s i := mul_star_self_nonneg _
  have he : 0 < X i j * Xᴴ j i := lt_of_le_of_ne (hp j)
    (Ne.symm (mul_ne_zero hn (star_ne_zero.mpr hn)))
  exact (Finset.sum_pos' (fun s _ => hp s) ⟨j,Finset.mem_univ _,he⟩).ne'

theorem both (h : ThroughEquality k Γ a S) (hc : CopyCone k Γ a)
    {X : Sq (A × A)} (hx : X ∈ S) (i j : A × A) (hn : X i j ≠ 0) :
    links k Γ a i.1 i.2 ∧ links k Γ a j.1 j.2 :=
  ⟨h.row hc hx i j hn,(h.reverse hc).row hc (Set.mem_image_of_mem _ hx) j i
    (star_ne_zero.mpr hn)⟩

end ThroughEquality

theorem CopyCone.component (hc : CopyCone k Γ a) :
    ∃ T ⊆ insert 0 {M | Has k Γ (a ⊙ₕ a) M},
      ThroughEquality k Γ a (zClosure entries T) ∧
        ∀ X ∈ Neutral k Γ a, diagonal (flat X) ∈ zClosure entries T := by
  let F (X : Sq A) := diagonal (flat X)
  have he : Residual.PolynomialMap entries entries F := by
    rintro ⟨i,j⟩
    by_cases h : i = j
    · subst j
      exact ⟨MvPolynomial.X i,fun X => by rw [MvPolynomial.eval_X]; simp [entries,F,flat]⟩
    exact ⟨MvPolynomial.C 0,fun X => by rw [MvPolynomial.eval_C]; simp [entries,F,h]⟩
  have hp := (Neutral.prime hc.wire).image he
  let D := insert 0 {M | Has k Γ (a ⊙ₕ a) M}
  have hh : F '' Neutral k Γ a ⊆ zClosure entries D := by
    rintro _ ⟨X,hx,rfl⟩
    exact (hc.inflate (Neutral.cone hx)).drawings
  obtain ⟨T,ht,hg,hs⟩ := hp.hull hh
  exact ⟨T,ht,⟨hs.closed,hg (Set.mem_image_of_mem _ (Neutral.one hc.wire)),
      fun _ hx => ConeMap.of_drawings (zClosure_mono ht hx)⟩,fun _ hx => hg
        (Set.mem_image_of_mem _ hx)⟩

end Holant.Replica

import Holant.ConeCopies
import Holant.Neutral

/-! # Classical matrices and the equivalence relation on a prime family -/

open Matrix
open scoped ComplexOrder
noncomputable section
namespace Holant.Replica
open Classical Words

variable {A : Type} [Fintype A] [DecidableEq A] {k : Subfield ℂ} {Γ : Menu} {a : Bundle A}
  {X Y : Sq A}

namespace CopyCone

theorem flipIn (h : CopyCone k Γ a) : ConeMap k Γ a a.dual 1 := by
  unfold ConeMap
  rw [Bundle.dual_dual]
  exact (h.two true true).same fun _ => by simp [one_apply,delta]

theorem flipOut (h : CopyCone k Γ a) : ConeMap k Γ a.dual a 1 :=
  (h.two false false).same fun _ => by simp [one_apply,delta]

theorem table (h : CopyCone k Γ a) (hx : ConeMap k Γ a a X) :
    InCone k Γ (a ⊙ₕ a) (flat X) := by
  have ht := hx.mul h.flipIn
  rw [Matrix.mul_one] at ht
  unfold ConeMap at ht
  rwa [Bundle.dual_dual] at ht

theorem gate (h : CopyCone k Γ a) (hx : InCone k Γ (a ⊙ₕ a) (flat X)) :
    ConeMap k Γ a a X := by
  have ht : ConeMap k Γ a a.dual X := by unfold ConeMap; rwa [Bundle.dual_dual]
  simpa only [Matrix.mul_one] using ht.mul h.flipOut

theorem transpose (h : CopyCone k Γ a) (hx : ConeMap k Γ a a X) :
    ConeMap k Γ a a Xᵀ :=
  h.gate (((h.table hx).perm (.comm _ _)).same (fun _ => rfl))

theorem conj (h : CopyCone k Γ a) (hx : ConeMap k Γ a a X) :
    ConeMap k Γ a a (X.map star) :=
  h.gate ((h.pair h).conjugate (h.table hx))

theorem adjoint (h : CopyCone k Γ a) (hx : ConeMap k Γ a a X) :
    ConeMap k Γ a a Xᴴ := h.transpose (h.conj hx)

theorem product (h : CopyCone k Γ a) (hx : ConeMap k Γ a a X) (hy : ConeMap k Γ a a Y) :
    ConeMap k Γ a a (Matrix.of fun i j => X i j * Y i j) :=
  h.gate ((h.pair h).pointwise (h.table hx) (h.table hy))

theorem inflate (h : CopyCone k Γ a) (hx : ConeMap k Γ a a X) :
    ConeMap k Γ (a ⊙ₕ a) (a ⊙ₕ a) (diagonal (flat X)) :=
  (h.pair h).diagonalize (h.table hx)

end CopyCone

def links (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (i j : A) :=
  ∃ X ∈ Neutral k Γ a, X i j ≠ 0

def absolute (X : Sq A) : Sq A := Matrix.of fun i j => star (X i j) * X i j

namespace Neutral

theorem transposed (h : CopyCone k Γ a) (hx : X ∈ Neutral k Γ a) :
    Xᵀ ∈ Neutral k Γ a := by
  obtain ⟨S,hs,hi,hx,hg⟩ := hx
  have hp := hs.image (F := Matrix.transpose) (d := entries)
    (fun i => PolyFn.var entries (i.2,i.1))
  refine subset hp ⟨1,hi,transpose_one⟩ ?_ (Set.mem_image_of_mem _ hx)
  rintro _ ⟨Y,hy,rfl⟩
  exact h.transpose (hg Y hy)

theorem absolute_mem (h : CopyCone k Γ a) (hx : X ∈ Neutral k Γ a) :
    absolute X ∈ Neutral k Γ a := by
  have hp := prime h.wire
  have hs := hp.conjugate (d := entries) (fun M => M.map star) id (fun _ _ => rfl)
  let F (M N : Sq A) := Matrix.of fun i j => M i j * N i j
  have hh := hs.product (F := F) (e := entries) hp
    (fun N i => (PolyFn.var entries i).mul (.const _ _))
    (fun M i => (PolyFn.const _ _).mul (.var entries i))
  have hi := one h.wire
  refine subset hh ⟨_,Set.mem_image_of_mem _ hi,1,hi,?_⟩ ?_
    ⟨_,Set.mem_image_of_mem _ hx,X,hx,rfl⟩
  · ext i j; simp [F,one_apply]
  rintro _ ⟨_,⟨M,hm,rfl⟩,N,hn,rfl⟩
  exact h.product (h.conj (cone hm)) (cone hn)

end Neutral

theorem link_equiv (h : CopyCone k Γ a) : Equivalence (links k Γ a) := by
  constructor
  · intro i
    exact ⟨1,Neutral.one h.wire,by simp⟩
  · rintro i j ⟨X,hx,he⟩
    exact ⟨_,Neutral.transposed h hx,he⟩
  · rintro i j l ⟨X,hx,he⟩ ⟨Y,hy,hg⟩
    refine ⟨_,Neutral.mul (Neutral.absolute_mem h hx) (Neutral.absolute_mem h hy),?_⟩
    rw [Matrix.mul_apply]
    have hn (M : Sq A) (i j) : 0 ≤ absolute M i j := star_mul_self_nonneg _
    have hp (M : Sq A) (i j) (h : M i j ≠ 0) : 0 < absolute M i j :=
      lt_of_le_of_ne (hn M i j) (Ne.symm (mul_ne_zero (star_ne_zero.mpr h) h))
    exact (Finset.sum_pos' (fun r _ => mul_nonneg (hn X i r) (hn Y r l))
      ⟨j,Finset.mem_univ _,mul_pos (hp X i j he) (hp Y j l hg)⟩).ne'

end Holant.Replica

import Holant.ActualClosure

/-!
# The irreducible family through identity

Take the union of all irreducible matrix families through identity in
the cone. Multiplication gives a common irreducible family for each
two, hence the union itself is irreducible. Singular matrices are allowed.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant
open Classical Words

theorem Words.PrimeSet.conjugate {U V I J : Type} {S : Set U}
    {c : U → I → ℂ} {d : V → J → ℂ} (h : PrimeSet c S)
    (F : U → V) (r : J → I) (he : ∀ u i, d (F u) i = star (c u (r i))) :
    PrimeSet d (F '' S) := by
  let f (u : U) (j : J) := c u (r j)
  have ht (p : MvPolynomial J ℂ) : PolyFn c (fun u => star (eval (d (F u)) p)) := by
    have hh : Residual.PolynomialMap c id f := fun j => PolyFn.var c (r j)
    have hg := hh.pull (MvPolynomial.map (starRingEnd ℂ) p)
    have hy : (fun u => star (eval (d (F u)) p)) =
        fun u => eval (f u) (MvPolynomial.map (starRingEnd ℂ) p) := by
      funext u
      rw [Replica.eval_star,show d (F u) = (fun i => star (f u i)) from funext (he u)]
    rw [hy]
    exact hg
  refine ⟨h.1.image _,fun p q hpq => ?_⟩
  have hh (u) (hu : u ∈ S) :
      star (eval (d (F u)) p) * star (eval (d (F u)) q) = 0 := by
    rw [mul_comm,← star_mul,hpq (F u) (Set.mem_image_of_mem _ hu),star_zero]
  simpa only [Set.forall_mem_image,star_eq_zero] using h.test (ht p) (ht q) hh

namespace Replica
variable {A : Type} [DecidableEq A] {k : Subfield ℂ} {Γ : Menu} {a : Bundle A}
  {X Y : Sq A}

def Neutral (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : Set (Sq A) :=
  {X | ∃ S, PrimeSet entries S ∧ 1 ∈ S ∧ X ∈ S ∧ ∀ M ∈ S, ConeMap k Γ a a M}

namespace Neutral

theorem cone (h : X ∈ Neutral k Γ a) : ConeMap k Γ a a X := by
  obtain ⟨_,_,_,hx,hs⟩ := h
  exact hs X hx

theorem one (h : ConeMap k Γ a a 1) : 1 ∈ Neutral k Γ a :=
  ⟨{1},single_prime _ _,rfl,rfl,fun _ he => (Set.mem_singleton_iff.mp he).symm ▸ h⟩

theorem subset {S : Set (Sq A)} (hs : PrimeSet entries S) (ho : 1 ∈ S)
    (h : ∀ M ∈ S, ConeMap k Γ a a M) : S ⊆ Neutral k Γ a :=
  fun _ hx => ⟨S,hs,ho,hx,h⟩

variable [Fintype A]

theorem join (hx : X ∈ Neutral k Γ a) (hy : Y ∈ Neutral k Γ a) :
    ∃ S, PrimeSet entries S ∧ X ∈ S ∧ Y ∈ S ∧ X*Y ∈ S ∧ S ⊆ Neutral k Γ a := by
  obtain ⟨S,hs,ho,hx,ht⟩ := hx
  obtain ⟨D,hd,hi,hy,hv⟩ := hy
  have hp := hs.product (F := (· * ·)) hd poly_right poly_left
  refine ⟨_,hp,⟨X,hx,1,hi,Matrix.mul_one _⟩,⟨1,ho,Y,hy,Matrix.one_mul _⟩,⟨X,hx,Y,hy,rfl⟩,
    subset hp ⟨1,ho,1,hi,Matrix.mul_one _⟩ ?_⟩
  rintro _ ⟨M,hm,N,hn,rfl⟩
  exact (ht M hm).mul (hv N hn)

theorem mul (hx : X ∈ Neutral k Γ a) (hy : Y ∈ Neutral k Γ a) : X*Y ∈ Neutral k Γ a := by
  obtain ⟨_,_,_,_,h,hs⟩ := join hx hy
  exact hs h

theorem prime (h : ConeMap k Γ a a 1) : PrimeSet entries (Neutral k Γ a) := by
  refine ⟨⟨1,one h⟩,fun p q hpq => ?_⟩
  by_contra! hh
  obtain ⟨⟨X,hx,hp⟩,Y,hy,hq⟩ := hh
  obtain ⟨_,hs,h₁,h₂,_,he⟩ := join hx hy
  exact (hs.2 p q fun M hm => hpq M (he hm)).elim (fun g => hp (g _ h₁))
    (fun g => hq (g _ h₂))

end Neutral
end Replica
end Holant

import Holant.JetSelection

/-!
# Transferring equations at a boundary of a projection

The tuples consist of hidden and visible coordinates. A move changes
only the visible part. We need to correct a visible tuple over nilpotent
extensions, retaining the polynomial identities of all moves. This
implies density of genuine solutions at the specified point.
-/

open MvPolynomial
noncomputable section
namespace Holant.Jets
open Classical Words

variable {I J N R : Type} [CommRing R] [Algebra ℂ R] {V : Set (J ⊕ I → ℂ)}
  {F : N → I → MvPolynomial I ℂ} {Q : Ideal (MvPolynomial I ℂ)} {x : I → ℂ}

def move (F : N → I → MvPolynomial I ℂ) (n : N) (v : I → R) : I → R :=
  fun i => aeval v (F n i)

def Corrects (F : N → I → MvPolynomial I ℂ) (Q : Ideal (MvPolynomial I ℂ)) (x : I → ℂ) :=
  ∀ {R : Type} [CommRing R] [Algebra ℂ R] (e : R →ₐ[ℂ] ℂ), Residue e →
    ∀ v : I → R, (∀ i, e (v i) = x i) → Function.Surjective (aeval (R := ℂ) v) →
    ∃ y : I → R, (∀ i, e (y i) = x i) ∧ Solution Q y ∧
      ∀ p : PairPoly I, (∀ n, aeval (Sum.elim v (move F n v)) p = 0) →
        aeval (Sum.elim v y) p = 0

def Stable (V : Set (J ⊕ I → ℂ)) (F : N → I → MvPolynomial I ℂ) :=
  ∀ z ∈ V, ∀ n : N, Sum.elim (z ∘ Sum.inl) (move F n (erase z)) ∈ V

theorem poly_move (F : N → I → MvPolynomial I ℂ) (n) :
    Residual.PolynomialMap id id (move (R := ℂ) F n) :=
  fun i => ⟨F n i,fun x => by simp [move,aeval_eq_eval]⟩

theorem run_move (F : N → I → MvPolynomial I ℂ) (n) (v : I → R) (p : PairPoly I) :
    aeval v (aeval (Sum.elim X (F n)) p) = aeval (Sum.elim v (move F n v)) p := by
  change ((aeval v).comp (aeval (Sum.elim X (F n)))) p = _
  rw [comp_aeval]
  congr 2
  funext i
  cases i <;> simp [move]

theorem detect {S : Set (I → ℂ)} {p : MvPolynomial I ℂ} (r : ℕ)
    (hs : PrimeSet id S) [Finite I] (hx : x ∈ zClosure id S) (hc : Corrects F Q x)
    (h : Fits S (move F) Q (rename Sum.inr (p^r))) : eval x p = 0 := by
  obtain ⟨a,t,ha,ht,he⟩ := h
  obtain ⟨j⟩ := select hs hx ha
  obtain ⟨y,hy,hq,hf⟩ := hc j.e j.residue j.v j.at_point j.onto
  have hh (n) : aeval (Sum.elim j.v (move F n j.v)) t = 0 := by
    rw [← run_move]
    apply j.test
    intro w hw
    rw [← aeval_eq_eval,run_move,aeval_eq_eval]
    exact ht w hw n
  have hz := hf t hh
  rw [he _ _ hq,aeval_rename,show Sum.elim j.v y ∘ Sum.inr = y from rfl,map_pow] at hz
  by_contra hn
  have hu : IsUnit (aeval y p) := j.residue.unit (by
    change (j.e.comp (aeval y)) p ≠ 0
    rw [comp_aeval,funext hy,aeval_eq_eval]
    exact hn)
  exact j.nonzero ((hu.pow r).mul_right_cancel (hz.trans (zero_mul _).symm))

theorem transfer [Finite I] [Finite J] (hV : Stable V F)
    (hx : x ∈ zClosure id (erase '' V)) (hc : Corrects F Q x) :
    x ∈ zClosure id (erase '' {z ∈ zClosure id V | erase z ∈ zeroLocus ℂ Q}) := by
  intro p hp
  obtain ⟨S,hs,hh,hS⟩ := prime_piece hx
  obtain ⟨r,L,fL,q,b,hq,hb⟩ := certificate (V := V) (Q := Q) p
    (fun z hz e => hp _ ⟨z,⟨hz,e⟩,rfl⟩)
  apply detect r hS hh hc (p := p)
  refine eliminate (Q := Q) hS (poly_move F) (fun i => rename Sum.inr (q i)) ?_ Finset.univ (rename Sum.inr (p^r)) ?_
  · intro i R _ _ v y hy
    rw [aeval_rename]
    exact hy _ (hq i)
  intro w hw
  obtain ⟨z,hz,rfl⟩ := hs hw
  refine ⟨fun i => b i (z ∘ Sum.inl),fun n => ?_⟩
  simp only [eval_rename,map_pow,Function.comp_def,Sum.elim_inr]
  have hh := hb _ (hV z hz n)
  simp only [erase,Function.comp_def,Sum.elim_inr,Sum.elim_inl] at hh ⊢
  exact hh

end Holant.Jets

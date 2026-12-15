import Holant.PrimeHull
import Holant.ConeField

/-!
# Scalar multiples and the actual diagram set

Every drawing may be scaled by natural numbers. Consequently the cone
is the ordinary algebraic closure of the drawings with zero adjoined.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant.Replica
open Classical Words

variable {A : Type} {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {x : A → ℂ}
  {N : Sq A}

theorem InCone.drawings (h : InCone k Γ a x) :
    x ∈ zClosure id (insert 0 {y | Draw k Γ a y}) := by
  intro p hp
  refine h p ?_
  rintro _ (rfl|⟨y,hy,z,rfl⟩)
  · exact hp _ (Or.inl rfl)
  have he : line y p = 0 := by
    refine poly_nat fun n => ?_
    rw [line_eval]
    exact hp _ (Or.inr (Draw.scale _ (natCast_mem _ n) hy))
  exact (line_eval y z p).symm.trans (by rw [he,Polynomial.eval_zero])

theorem InCone.of_drawings (h : x ∈ zClosure id (insert 0 {y | Draw k Γ a y})) :
    InCone k Γ a x := by
  refine zClosure_mono ?_ h
  rintro _ (rfl|hy)
  · exact Or.inl rfl
  exact Or.inr ⟨_,hy,1,(one_smul ℂ _).symm⟩

theorem InCone.nonzero (h : InCone k Γ a x) (hx : x ≠ 0) :
    x ∈ zClosure id {y | Draw k Γ a y} := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  refine zClosure_mono ?_ ((PolyFn.var id i).on_open h.drawings hi)
  rintro _ ⟨rfl|hy,hh⟩
  · exact (hh rfl).elim
  exact hy

theorem ConeMap.drawings (h : ConeMap k Γ a a N) :
    N ∈ zClosure entries (insert 0 {M | Has k Γ a M}) := by
  intro p hp
  refine InCone.drawings h p ?_
  rintro y (rfl|hy)
  · exact hp 0 (Or.inl rfl)
  exact hp (square y) (Or.inr hy)

theorem ConeMap.of_drawings (h : N ∈ zClosure entries (insert 0 {M | Has k Γ a M})) :
    ConeMap k Γ a a N := by
  apply InCone.of_drawings
  intro p hp
  refine h p ?_
  rintro M (rfl|hm)
  · exact hp 0 (Or.inl rfl)
  exact hp (flat M) (Or.inr hm)

theorem ConeMap.closed {S : Set (Sq A)} (h : ∀ M ∈ S, ConeMap k Γ a a M)
    (hx : N ∈ zClosure entries S) : ConeMap k Γ a a N := by
  intro p hp
  apply hx
  exact fun M hm => h M hm p hp

end Holant.Replica

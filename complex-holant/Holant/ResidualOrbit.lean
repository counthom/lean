import Holant.ResidualCut

/-!
# Changing coordinates at a fixed cut

Entries on the matched diagonal blocks are polynomial coordinates of the
ambient family. All characteristic polynomials are constant on the Zariski
closure of the simultaneous block similarity orbit of a fixed family.
-/

namespace Holant.Residual
open Matrix MvPolynomial

variable {α I J : Type*} {V : α → Type*}

/-- Read off the diagonal sectors of a matrix on the whole matched direct sum. -/
def readBlocks (V : α → Type*) (T : I → Matrix (Σ a, V a) (Σ a, V a) ℂ) : I → Blocks V :=
  fun i a => Matrix.of fun r s => T i ⟨a, r⟩ ⟨a, s⟩

def rawEntries {D : Type*} (T : I → Matrix D D ℂ) (p : I × D × D) : ℂ :=
  T p.1 p.2.1 p.2.2

theorem readBlocks_polynomial (V : α → Type*) :
    PolynomialMap (rawEntries (I := I)) familyEntries (readBlocks V) := by
  rintro ⟨i, a, r, s⟩
  refine ⟨X (i, ⟨a, r⟩, ⟨a, s⟩), fun T => ?_⟩
  rw [eval_X]
  rfl

theorem readBlocks_closure {S : Set (I → Matrix (Σ a, V a) (Σ a, V a) ℂ)}
    {T : I → Matrix (Σ a, V a) (Σ a, V a) ℂ} (ht : T ∈ zClosure rawEntries S) :
    readBlocks V T ∈ familyClosure (readBlocks V '' S) :=
  (readBlocks_polynomial V).map_zClosure ht fun F hf => subset_zClosure _ _ ⟨F, hf, rfl⟩

variable [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Orbit closure of one family under all simultaneous sector similarities. -/
def similarityClosure (T : I → Blocks V) :=
  familyClosure (Set.range fun g => transform g T)

theorem similarityClosure_in_target {S : Set (I → Blocks V)} {T : I → Blocks V}
    (ht : T ∈ familyClosure S) : similarityClosure T ⊆ targetClosure S := by
  intro Y hy
  apply zClosure_trans hy
  rintro _ ⟨g, rfl⟩
  exact subset_zClosure _ _ ⟨T, ht, g, rfl⟩

theorem eval_charpoly_coeff (T : I → Blocks V) (i : I) (a : α) (n : ℕ) :
    eval (familyEntries T) ((genericMember V i a).charpoly.coeff n) =
      (T i a).charpoly.coeff n := by
  rw [← Polynomial.coeff_map, ← Matrix.charpoly_map, ← RingHom.mapMatrix_apply, eval_member]

theorem similarityClosure_charpoly {T Y : I → Blocks V} (hy : Y ∈ similarityClosure T)
    (i : I) (a : α) : (Y i a).charpoly = (T i a).charpoly := by
  apply Polynomial.ext
  intro n
  let p := (genericMember V i a).charpoly.coeff n - C ((T i a).charpoly.coeff n)
  have he (F : I → Blocks V) :
      eval (familyEntries F) p = (F i a).charpoly.coeff n - (T i a).charpoly.coeff n := by
    rw [show p = _ from rfl, map_sub, eval_charpoly_coeff, eval_C]
  apply sub_eq_zero.mp
  rw [← he]
  apply mem_zClosure_iff.mp hy
  rintro _ ⟨g, rfl⟩
  rw [he]
  change (similarity (g a) (T i a)).charpoly.coeff n - (T i a).charpoly.coeff n = 0
  rw [similarity_charpoly, sub_self]

/-- Over a finite field the initial return can be powered to identity. -/
theorem finite_return_power {D k : Type*} [Fintype D] [DecidableEq D] [Field k] [Finite k]
    {M : Matrix D D k} (h : IsUnit M) : ∃ n : ℕ, 0 < n ∧ M ^ n = 1 := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite u).exists_pow_eq_one
  exact ⟨n, hn, by rw [← Units.val_pow_eq_pow_val, he, Units.val_one]⟩

/-- The selected assignment gives unit eigenvalues at the target, with no
separate assumption concerning the characteristic polynomial there. -/
theorem unit_assignment_at_target {O L k Γ₀ : Type*} [CommRing O] [Field k] [Field L]
    [LinearOrderedCommGroupWithZero Γ₀] [Algebra O L] [Fintype J] [∀ a, Nonempty (V a)]
    {σ : J → I} {T : I → Lifted O V} {Y : I → Lifted L V}
    {ρ : O →+* k} {v : Valuation L Γ₀} (e : L →+* ℂ)
    (h : ReducesToOne ρ σ T)
    (hc : Controls σ (complexFamily (e.comp (algebraMap O L)) T))
    (hv : v.Integers O) (hρ : ∀ x, v (algebraMap O L x) < 1 → ρ x = 0)
    (hy : complexFamily e Y ∈ similarityClosure (complexFamily (e.comp (algebraMap O L)) T))
    (a : α) (hd : (Fintype.card (V a) : k) ≠ 0) :
    ∃ j, IsUnit (ρ.mapMatrix (T (σ j) a)) ∧ IsUnit (Y (σ j) a) ∧ UnitRoots v (Y (σ j) a) := by
  have hi : Function.Injective (e.comp (algebraMap O L)) := e.injective.comp hv.hom_inj
  refine unit_assignment (ι := e.comp (algebraMap O L)) (T := T) (Y := Y)
    hi h hc hv hρ ?_ a hd
  intro i b
  have he := similarityClosure_charpoly hy i b
  simp only [complexFamily, RingHom.mapMatrix_apply, Matrix.charpoly_map] at he
  apply Polynomial.map_injective e e.injective
  rwa [Polynomial.map_map]

end Holant.Residual

import Mathlib.RingTheory.Nullstellensatz

/-!
# Zariski closure and translates of a sequence

The definitions use ordinary multivariate polynomials over the coefficient field.
A Noetherian argument lets a polynomial identity pass from all sufficiently late
terms of a sequence to one fixed term, uniformly in the polynomial. This will give
inversion directly in the closure of positive powers, even on a supported summand.
-/

namespace Holant.Residual
open MvPolynomial

variable {k U V ι κ : Type*} [Field k] {c : U → ι → k} {d : V → κ → k}
  {S : Set U} {T : Set V} {x : U}

/-- The affine Zariski closure in the given coordinates. -/
def zClosure (c : U → ι → k) (S : Set U) : Set U :=
  c ⁻¹' zeroLocus k (vanishingIdeal k (c '' S))

theorem mem_zClosure_iff :
    x ∈ zClosure c S ↔ ∀ p : MvPolynomial ι k,
      (∀ y ∈ S, eval (c y) p = 0) → eval (c x) p = 0 := by
  simp only [zClosure, Set.mem_preimage, mem_zeroLocus_iff, mem_vanishingIdeal_iff,
    aeval_eq_eval, Set.forall_mem_image]

theorem subset_zClosure (c : U → ι → k) (S : Set U) : S ⊆ zClosure c S :=
  fun x hx => mem_zClosure_iff.mpr fun _ h => h x hx

theorem zClosure_trans {S' : Set U} (hx : x ∈ zClosure c S) (hs : S ⊆ zClosure c S') :
    x ∈ zClosure c S' :=
  mem_zClosure_iff.mpr fun p hp =>
    mem_zClosure_iff.mp hx p fun _ hy => mem_zClosure_iff.mp (hs hy) p hp

/-- It suffices that p vanish on the open part of S where q does not vanish. -/
theorem zClosure_on_open (hx : x ∈ zClosure c S) (p q : MvPolynomial ι k)
    (hq : eval (c x) q ≠ 0) (hp : ∀ y ∈ S, eval (c y) q ≠ 0 → eval (c y) p = 0) :
    eval (c x) p = 0 := by
  have he := mem_zClosure_iff.mp hx (q * p) (by
    intro y hy
    rw [map_mul]
    by_cases h : eval (c y) q = 0
    · exact mul_eq_zero_of_left h _
    · exact mul_eq_zero_of_right _ (hp y hy h))
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hq

/-- Polynomiality in explicitly specified coordinates. -/
def PolynomialMap (c : U → ι → k) (d : V → κ → k) (f : U → V) : Prop :=
  ∀ i, ∃ p : MvPolynomial ι k, ∀ x, eval (c x) p = d (f x) i

theorem PolynomialMap.pull {f : U → V} (hf : PolynomialMap c d f) (p : MvPolynomial κ k) :
    ∃ q : MvPolynomial ι k, ∀ y, eval (c y) q = eval (d (f y)) p := by
  choose g hg using hf
  refine ⟨aeval g p, fun y => ?_⟩
  have he : (aeval (R := k) (c y)).comp (aeval g) = aeval (d (f y)) := by
    rw [comp_aeval]
    congr 1
    funext i
    rw [aeval_eq_eval]
    exact hg i y
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using DFunLike.congr_fun he p

theorem PolynomialMap.map_zClosure {f : U → V} (hf : PolynomialMap c d f)
    (hx : x ∈ zClosure c S) (hs : ∀ y ∈ S, f y ∈ zClosure d T) :
    f x ∈ zClosure d T := by
  apply mem_zClosure_iff.mpr
  intro p hp
  obtain ⟨q, hq⟩ := hf.pull p
  rw [← hq]
  apply mem_zClosure_iff.mp hx
  intro y hy
  rw [hq]
  exact mem_zClosure_iff.mp (hs y hy) p hp

/-- One term lies in the Zariski closure of every later tail of the sequence. -/
theorem exists_tail_point [Finite ι] (c : U → ι → k) (y : ℕ → U) :
    ∃ n, ∀ m ≥ n, y n ∈ zClosure c (y '' Set.Ici m) := by
  let ideals : ℕ →o Ideal (MvPolynomial ι k) := {
    toFun n := vanishingIdeal k (c '' (y '' Set.Ici n))
    monotone' := fun _ _ h => vanishingIdeal_anti_mono
      (Set.image_mono (Set.image_mono (Set.Ici_subset_Ici.mpr h))) }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (MvPolynomial ι k) (MvPolynomial ι k)) ideals
  refine ⟨n, fun m hm => ?_⟩
  change c (y n) ∈ zeroLocus k (ideals m)
  rw [← hn m hm]
  exact subset_zClosure c (y '' Set.Ici n) ⟨n, Set.self_mem_Ici, rfl⟩

/-- If a polynomial translate sends its distinguished term to x and the remaining
tail into S, x lies in the closure of S. -/
theorem zClosure_of_translates [Finite ι] (c : U → ι → k) (y : ℕ → U)
    (f : ℕ → U → V) (hf : ∀ n, PolynomialMap c d (f n)) (hx : V)
    (he : ∀ n, f n (y n) = hx)
    (ht : ∀ n, ∃ r, ∀ m ≥ r, f n (y m) ∈ T) : hx ∈ zClosure d T := by
  obtain ⟨n, hn⟩ := exists_tail_point c y
  obtain ⟨r, hr⟩ := ht n
  rw [← he n]
  apply (hf n).map_zClosure (hn (max n r) (le_max_left _ _))
  rintro _ ⟨m, hm, rfl⟩
  exact subset_zClosure _ _ (hr m ((le_max_right n r).trans hm))


/-- In a monoid with polynomial left translations the inverse of a unit lies
in the closure of its positive powers. No scalar multiples have been added. -/
theorem inverse_mem_zClosure_powers {A : Type*} [Monoid A] [Finite ι] (c : A → ι → k)
    (h : ∀ a : A, PolynomialMap c c (a * ·)) (u : Aˣ) :
    (↑u⁻¹ : A) ∈ zClosure c (Set.range fun n : ℕ => (u : A) ^ (n + 1)) := by
  apply zClosure_of_translates c (fun n => (u : A) ^ n)
    (fun n y => (↑((u ^ (n + 1))⁻¹) : A) * y) (fun n => h _) _
  · intro n
    change (↑((u ^ (n + 1))⁻¹) : A) * ↑(u ^ n) = _
    rw [← Units.val_mul, pow_succ, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  · intro n
    refine ⟨n + 1 + 1, fun m hm => ?_⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
    refine ⟨l, ?_⟩
    rw [Nat.add_assoc (n + 1) 1 l, Nat.add_comm 1 l, pow_add _ (n + 1), ← mul_assoc,
      ← Units.val_pow_eq_pow_val, Units.inv_mul, one_mul]

end Holant.Residual

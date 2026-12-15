import Mathlib.Algebra.MvPolynomial.Funext
import Holant.PowerJets
import Holant.Rules

/-!
# Multiplicative sets of matrices and their scalar closures
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant.Words
open Classical

variable {A B I : Type} [Fintype A] [DecidableEq A] {M N : Sq A}
  {S T : Set (Sq A)}

def cone (S : Set (Sq A)) := zClosure entries {X | ∃ z : ℂ, ∃ Y ∈ S, X = z • Y}
def scales (S : Set (Sq A)) := {X | ∃ z : ℂ, ∃ Y ∈ S, X = z • Y}

omit [Fintype A] [DecidableEq A] in
theorem scaled (h : M ∈ S) (z : ℂ) : z • M ∈ cone S := mem_zClosure ⟨z,M,h,rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem actual (h : M ∈ S) : M ∈ cone S :=
  mem_zClosure ⟨1,M,h,(one_smul ℂ _).symm⟩

omit [Fintype A] [DecidableEq A] in
theorem cone_scale (h : M ∈ cone S) (z : ℂ) : z • M ∈ cone S := by
  refine zClosure_map (F := fun X : Sq A => z • X) (c := entries) (d := entries)
    (fun i => (PolyFn.const _ z).mul (PolyFn.var entries i)) h ?_
  rintro _ ⟨t,Y,hy,rfl⟩
  rw [smul_smul]
  exact scaled hy _

omit [Fintype A] [DecidableEq A] in
theorem cone_of (h : M ∈ cone S) (hs : S ⊆ cone T) : M ∈ cone T := by
  intro p hp
  apply h
  rintro _ ⟨z,Y,hy,rfl⟩
  exact cone_scale (hs hy) z p hp

omit [DecidableEq A] in
theorem poly_mul {U : Type} {c : U → I → ℂ} {F G : U → Sq A}
    (hf : Residual.PolynomialMap c entries F) (hg : Residual.PolynomialMap c entries G) :
    Residual.PolynomialMap c entries (fun x => F x * G x) := by
  intro i
  exact PolyFn.sum (v := fun (x : U) j => F x i.1 j * G x j i.2)
    (fun j => PolyFn.mul (hf (i.1,j)) (hg (j,i.2)))

omit [Fintype A] [DecidableEq A] in
theorem poly_id : Residual.PolynomialMap entries entries (id : Sq A → Sq A) :=
  fun i => PolyFn.var _ i

omit [Fintype A] [DecidableEq A] in
theorem poly_const (M : Sq A) :
    Residual.PolynomialMap entries entries (fun _ : Sq A => M) := fun _ => PolyFn.const _ _

omit [DecidableEq A] in
theorem poly_left (M : Sq A) : Residual.PolynomialMap entries entries (M * ·) :=
  poly_mul (poly_const M) poly_id

omit [DecidableEq A] in
theorem poly_right (M : Sq A) : Residual.PolynomialMap entries entries (· * M) :=
  poly_mul poly_id (poly_const M)

theorem poly_pow (m : ℕ) :
    Residual.PolynomialMap entries entries (fun X : Sq A => X^m) := by
  induction m with
  | zero => simp only [pow_zero]; exact poly_const _
  | succ m ih => simp only [pow_succ]; exact poly_mul ih poly_id

omit [DecidableEq A] in
theorem cone_mul (hs : ∀ X ∈ S, ∀ Y ∈ S, X * Y ∈ S)
    (h : M ∈ cone S) (g : N ∈ cone S) : M*N ∈ cone S := by
  refine zClosure_map (F := (· * N)) (c := entries) (d := entries) (poly_right N) h ?_
  rintro _ ⟨z,X,hx,rfl⟩
  rw [Matrix.smul_mul]
  apply cone_scale
  refine zClosure_map (F := (X * ·)) (c := entries) (d := entries) (poly_left X) g ?_
  rintro _ ⟨w,Y,hy,rfl⟩
  rw [Matrix.mul_smul]
  exact scaled (hs _ hx _ hy) _

theorem pow_pos (hs : ∀ X ∈ S, ∀ Y ∈ S, X * Y ∈ S) (h : M ∈ S) (n : ℕ) :
    M^(n+1) ∈ S := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ]; exact hs _ ih _ h

theorem cone_inverse (hs : ∀ X ∈ S, ∀ Y ∈ S, X * Y ∈ S)
    (u : (Sq A)ˣ) (hu : (u : Sq A) ∈ S) : (↑u⁻¹ : Sq A) ∈ cone S := by
  have he := zClosure_iff.mpr (Residual.inverse_mem_zClosure_powers entries poly_left u)
  refine zClosure_mono ?_ he
  rintro _ ⟨n,rfl⟩
  exact ⟨1,_,pow_pos hs hu n,(one_smul ℂ _).symm⟩

omit [Fintype A] [DecidableEq A] in
theorem PrimeSet.scalars {I : Type} (F : (I → ℂ) → Sq A)
    (h : Residual.PolynomialMap id entries F) : PrimeSet entries (Set.range F) := by
  have hp : PrimeSet id (Set.univ : Set (I → ℂ)) := by
    refine ⟨Set.univ_nonempty,fun p q hpq => ?_⟩
    have hz : p*q = 0 := MvPolynomial.funext fun x => by
      rw [map_mul,map_zero]; exact hpq x trivial
    rcases mul_eq_zero.mp hz with he|he <;> simp [he]
  simpa only [Set.image_univ] using hp.image h

end Holant.Words

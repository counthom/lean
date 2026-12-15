import Holant.Sheets

/-!
# Linear tests on pure powers

Read the homogeneous pieces of p along the line t ↦ t x.
The coefficient of degree m is a linear test on the m-fold power of x.
-/

open Polynomial
noncomputable section
namespace Holant.Replica
open Classical

variable {A : Type}

abbrev PowerSpace (m : ℕ) (A : Type) := (Fin m → A) → ℂ

def line (x : A → ℂ) : MvPolynomial A ℂ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom C (fun i => C (x i) * X)

theorem line_eval (x : A → ℂ) (z : ℂ) (p : MvPolynomial A ℂ) :
    eval z (line x p) = MvPolynomial.eval (z • x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [line]
  | add p q hp hq => rw [map_add,eval_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,eval_mul,hp,map_mul,MvPolynomial.eval_X]
    simp only [line,MvPolynomial.eval₂Hom_X',eval_mul,eval_C,eval_X,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm (x i)]

def takeFirst (m : ℕ) (i : A) : PowerSpace (m+1) A →ₗ[ℂ] PowerSpace m A where
  toFun x := fun t => x (Fin.cons i t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem take_pure (m : ℕ) (x : A → ℂ) (i : A) :
    takeFirst m i (purePower (m+1) x) = x i • purePower m x := by
  funext t
  change (∏ j, x ((Fin.cons i t : Fin (m+1) → A) j)) = x i * ∏ j, x (t j)
  rw [Fin.prod_univ_succ]
  simp

theorem linear_piece (p : MvPolynomial A ℂ) (m : ℕ) :
    ∃ L : PowerSpace m A →ₗ[ℂ] ℂ, ∀ x : A → ℂ, (line x p).coeff m = L (purePower m x) := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C c =>
    cases m with
    | zero =>
      let i : Fin 0 → A := Fin.elim0
      refine ⟨c • LinearMap.proj i,fun x => ?_⟩
      simp [line,purePower]
    | succ m => exact ⟨0,fun _ => by simp [line]⟩
  | add p q hp hq =>
    obtain ⟨F,hF⟩ := hp m
    obtain ⟨G,hG⟩ := hq m
    exact ⟨F+G,fun x => by rw [map_add,coeff_add,hF,hG,LinearMap.add_apply]⟩
  | mul_X p i hp =>
    have he (x : A → ℂ) : line x (p * MvPolynomial.X i) = line x p * C (x i) * X := by
      rw [map_mul,mul_assoc]
      simp only [line,MvPolynomial.eval₂Hom_X']
    cases m with
    | zero => exact ⟨0,fun x => by rw [he,coeff_mul_X_zero]; rfl⟩
    | succ m =>
      obtain ⟨F,hF⟩ := hp m
      refine ⟨F.comp (takeFirst m i),fun x => ?_⟩
      rw [he,coeff_mul_X,coeff_mul_C,hF,LinearMap.comp_apply,take_pure,map_smul,smul_eq_mul,
        mul_comm]

def Rays (S : Set (A → ℂ)) : Set (A → ℂ) :=
  insert 0 {w | ∃ x ∈ S, ∃ z : ℂ, w = z • x}

def Cone (S : Set (A → ℂ)) := zClosure id (Rays S)

def Degrees (S : Set (A → ℂ)) (m : ℕ) : Submodule ℂ (PowerSpace m A) :=
  Submodule.span ℂ (purePower m '' S)

variable {S : Set (A → ℂ)} {x : A → ℂ}

theorem Cone.of_degrees (h : ∀ m > 0, purePower m x ∈ Degrees S m) : x ∈ Cone S := by
  intro p hp
  have he (y : A → ℂ) (hy : y ∈ S) : line y p = 0 := by
    refine Polynomial.funext fun z => ?_
    rw [line_eval,eval_zero]
    exact hp _ (Or.inr ⟨y,hy,z,rfl⟩)
  have hz : line x p = 0 := by
    apply Polynomial.ext
    intro m
    rw [coeff_zero]
    cases m with
    | zero =>
      have e := line_eval x 0 p
      rw [zero_smul,← coeff_zero_eq_eval_zero] at e
      exact e.trans (hp _ (Or.inl rfl))
    | succ m =>
      obtain ⟨L,hL⟩ := linear_piece p (m+1)
      have hk : Degrees S (m+1) ≤ LinearMap.ker L := by
        apply Submodule.span_le.mpr
        rintro _ ⟨y,hy,rfl⟩
        rw [SetLike.mem_coe,LinearMap.mem_ker,← hL,he y hy,coeff_zero]
      rw [hL]
      exact hk (h _ (Nat.succ_pos m))
  have e := line_eval x 1 p
  rw [one_smul,hz,eval_zero] at e
  exact e.symm

end Holant.Replica

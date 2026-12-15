import Holant.TypedPairs
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial density of the compact group

On each fixed spectral basis use the infinite set of unit scalars to
obtain all Hermitian matrices. The line through the two Hermitian parts
of an arbitrary matrix gives the full statement. This argument allows an
arbitrary family of types, as each polynomial uses only finitely many.
-/
open Matrix MvPolynomial
noncomputable section
namespace Holant.Replica
open Classical

abbrev ArrayM := ∀ s : Site, Sq s.ι
abbrev GroupU := ∀ s : Site, unitary (Sq s.ι)
def matrices (g : GroupU) : ArrayM := fun s => g s
def values (M : ArrayM) (i : Cell) := M i.site i.row i.col

theorem circle_infinite : {z : ℂ | ‖z‖ = 1}.Infinite := by
  let f (x : ℝ) := ((x : ℂ) + Complex.I) / ((x : ℂ) - Complex.I)
  have hn (x : ℝ) : (x : ℂ) - Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  have hf : Function.Injective f := by
    intro x y he
    have e := (div_eq_div_iff (hn x) (hn y)).mp he
    have h := congrArg Complex.im e
    simp at h
    linarith
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨x,rfl⟩
  have he : ‖(x : ℂ) + Complex.I‖ = ‖(x : ℂ) - Complex.I‖ := by
    simpa [sub_eq_add_neg] using (Complex.norm_conj ((x : ℂ) - Complex.I))
  change ‖f x‖ = 1
  unfold f
  rw [norm_div,he,div_self (norm_ne_zero_iff.mpr (hn x))]

theorem diag_unitary {A : Type} [Fintype A] [DecidableEq A] (U : unitary (Sq A))
    (d : A → ℂ) (h : ∀ i, ‖d i‖ = 1) : diagIn U d ∈ unitary (Sq A) := by
  have h₁ : (fun i => star (d i) * d i) = (fun _ => (1:ℂ)) := by
    funext i
    change (starRingEnd ℂ) _ * _ = _
    rw [Complex.conj_mul',h,Complex.ofReal_one,one_pow]
  have h₂ : (fun i => d i * star (d i)) = (fun _ => (1:ℂ)) := by
    simp only [mul_comm (d _),h₁]
  have hs : star (diagIn U d) = diagIn U (fun i => star (d i)) := by
    simp [diagIn,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,diagonal_conjTranspose,Matrix.mul_assoc]; rfl
  have ho : diagIn U (fun _ => 1) = 1 := by
    simp [diagIn,Unitary.conjStarAlgAut_apply,diagonal_one]
  rw [Unitary.mem_iff,hs,diagIn_mul,diagIn_mul,h₁,h₂,ho]
  exact ⟨rfl,rfl⟩

theorem polynomial_image {J : Type*} (p : MvPolynomial Cell ℂ)
    (w : Cell → MvPolynomial J ℂ) (s : Set ℂ) (hi : s.Infinite)
    (h : ∀ x : J → ℂ, (∀ j, x j ∈ s) → eval (fun i => eval x (w i)) p = 0)
    (x : J → ℂ) : eval (fun i => eval x (w i)) p = 0 := by
  have he (y : J → ℂ) : eval y (eval₂Hom C w p) = eval (fun i => eval y (w i)) p := by
    clear h
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f i hf => simp only [map_mul,hf,eval₂Hom_X',eval_X]
  have hz : eval₂Hom C w p = 0 := by
    apply MvPolynomial.funext_set (fun _ => s) (fun _ => hi)
    intro y hy
    rw [he,map_zero]
    exact h y (fun j => hy j (Set.mem_univ _))
  rw [← he,hz,map_zero]

theorem unitary_to_hermitian (p : MvPolynomial Cell ℂ)
    (h : ∀ g : GroupU, eval (values (matrices g)) p = 0)
    (M : ArrayM) (hm : ∀ s, (M s).IsHermitian) : eval (values M) p = 0 := by
  let U := fun s => (hm s).eigenvectorUnitary
  let w (i : Cell) : MvPolynomial (Σ s : Site, s.ι) ℂ :=
    ∑ j, C ((U i.site).val i.row j * star ((U i.site).val i.col j)) * X ⟨i.site,j⟩
  let F (x : (Σ s : Site, s.ι) → ℂ) : ArrayM := fun s => diagIn (U s) (fun j => x ⟨s,j⟩)
  have he (x) : (fun i => eval x (w i)) = values (F x) := by
    funext i
    simp [w,F,values,diagIn_entry]
  let d : (Σ s : Site, s.ι) → ℂ := fun i => ↑((hm i.1).eigenvalues i.2)
  have hf : F d = M := funext fun s => (hm s).spectral_theorem.symm
  rw [← hf,← he]
  apply polynomial_image p w _ circle_infinite
  intro x hx
  rw [he]
  exact h (fun s => ⟨F x s,diag_unitary _ _ fun j => hx ⟨s,j⟩⟩)

theorem unitary_density (p : MvPolynomial Cell ℂ)
    (h : ∀ g : GroupU, eval (values (matrices g)) p = 0) : p = 0 := by
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  let M : ArrayM := fun s => Matrix.of fun i j => z ⟨s,i,j⟩
  let H : ArrayM := fun s => (realPart (M s) : Sq s.ι)
  let K : ArrayM := fun s => (imaginaryPart (M s) : Sq s.ι)
  let F (t : ℂ) : ArrayM := fun s => H s + t • K s
  let w (i : Cell) : MvPolynomial Unit ℂ := C (values H i) + X () * C (values K i)
  have he (x : Unit → ℂ) : (fun i => eval x (w i)) = values (F (x ())) := by
    funext i
    simp [w,F,values]
  have h₁ : values (F Complex.I) = z := by
    have : F Complex.I = M := funext fun s => realPart_add_I_smul_imaginaryPart _
    rw [this]
    exact funext fun ⟨_,_,_⟩ => rfl
  rw [← h₁,← he (fun _ => Complex.I)]
  apply polynomial_image p w _ (Set.infinite_range_of_injective Complex.ofReal_injective)
  intro x hx
  rw [he]
  apply unitary_to_hermitian p h
  intro s
  obtain ⟨t,ht⟩ := hx ()
  unfold F
  rw [← ht]
  exact (isHermitian_iff_isSelfAdjoint.mpr (realPart (M s)).property).add
    ((isHermitian_iff_isSelfAdjoint.mpr (imaginaryPart (M s)).property).smul (by simp [IsSelfAdjoint]))

end Holant.Replica

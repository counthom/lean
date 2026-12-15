import Holant.ChartPacking
import Mathlib.Data.Fintype.Powerset

/-!
# Count the distinct minors in the determinant factorization

Noninjective choices have a repeated column. Injective choices with
the same image give the same minor up to the sign of a permutation.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica
variable {Γ Δ Ω : Menu} {k : Subfield ℂ}
    {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {a : Bundle A} {b : Bundle B} {p q : Port}

namespace Overlap

abbrev Columns (A B : Type) [Fintype B] := {s : Finset A // s.card = Fintype.card B}

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
def order (s : Columns A B) : B ≃ s.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,s.property])

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
def pick (s : Columns A B) (i : B) : A := (order s i).val

omit [Fintype A] [DecidableEq B] in
theorem reorder {u : B → A} (h : Function.Injective u) :
    ∃ (s : Columns A B) (σ : Equiv.Perm B), u = pick s ∘ σ := by
  let s : Columns A B := ⟨Finset.univ.image u,
    (Finset.card_image_of_injective _ h).trans Finset.card_univ⟩
  let f : B → s.val := fun i => ⟨u i,Finset.mem_image_of_mem u (Finset.mem_univ _)⟩
  have g : Function.Bijective f := by
    refine ⟨fun _ _ e => h (congrArg Subtype.val e),?_⟩
    intro i
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp i.property
    exact ⟨j,Subtype.ext e⟩
  refine ⟨s,(Equiv.ofBijective f g).trans (order s).symm,?_⟩
  funext i
  simp [pick,f]

omit [Fintype A] [DecidableEq A] in
theorem coeff_det (L : Matrix B A ℂ) (u : B → A) :
    coeff L u = (L.submatrix id u).det := by
  rw [coeff,det_apply']
  rfl

theorem minor_weights (u : B → A) :
    ∃ w : Columns A B → ℂ, ∀ L : Matrix B A ℂ,
      coeff L u = ∑ s, coeff L (pick s) * w s := by
  by_cases h : Function.Injective u
  · obtain ⟨s,σ,rfl⟩ := reorder h
    refine ⟨fun t => if s = t then (↑↑(Equiv.Perm.sign σ) : ℂ) else 0,?_⟩
    intro L
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,coeff_det]
    rw [mul_comm]
    exact det_permute' σ (L.submatrix id (pick s))
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,b⟩ := h
  refine ⟨fun _ => 0,fun L => ?_⟩
  simp only [coeff_det,mul_zero,Finset.sum_const_zero]
  exact det_zero_of_column_eq b (fun t => congrArg (L t) e)

theorem minor_factor :
    ∃ g : Matrix A B ℂ → Columns A B → ℂ, ∀ (L : Matrix B A ℂ) (T : Matrix A B ℂ),
      (L * T).det = ∑ s, coeff L (pick s) * g T s := by
  choose w hw using (minor_weights (A := A) (B := B))
  refine ⟨fun T s => ∑ u, w u s * term T u,fun L T => ?_⟩
  rw [factor]
  have e : (∑ u, coeff L u * term T u) =
      ∑ u, (∑ s, coeff L (pick s) * w u s) * term T u :=
    Finset.sum_congr rfl fun u _ => congrArg (· * term T u) (hw u L)
  rw [e]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end Overlap
end Holant.Tower

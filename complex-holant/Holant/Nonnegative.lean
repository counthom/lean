import Holant.Readout

/-!
# Overlap test without a connected-component computation

If two columns of a nonnegative classical table overlap, restrict its
Gram table to the columns seen in one witnessing row. Every entry of
the restriction is positive. Its diagonal gate therefore tests every
minor on that support in a single application of (Q).
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {I J A : Type} {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {n : ℕ}

def embed [DecidableEq I] (e : J → I) : Matrix I J ℂ :=
  Matrix.of fun i j => if i = e j then 1 else 0

theorem embed_kron [DecidableEq I] (e : J → I) :
    embed e ⊗ₖ embed e = embed (Prod.map e e) := by
  ext ⟨i,j⟩ ⟨r,s⟩
  by_cases h : i = e r <;> by_cases g : j = e s <;> simp [embed,h,g]

variable [Fintype I] [DecidableEq I]

theorem embed_restrict (e : J → I) (M : Sq I) :
    restrictGate (embed e) M = M.submatrix e e := by
  ext
  simp [restrictGate,mul_apply,embed]

theorem embed_frame {e : J → I} (h : Function.Injective e) : Frame (embed e) := by
  unfold Frame
  have he := embed_restrict e (1 : Sq I)
  rwa [restrictGate,Matrix.mul_one,submatrix_one _ h] at he

omit [Fintype I] in
theorem embed_over (k : Subfield ℂ) (e : J → I) :
    Over k (embed e) ∧ Over k (embed e)ᴴ := by
  constructor <;> intro i j <;> simp only [embed,conjTranspose_apply,of_apply] <;> split <;> simp

def mask (d : I → ℂ) : Sq I := diagonal fun i => if d i = 0 then 0 else 1

omit [Fintype I] in
theorem mask_over (k : Subfield ℂ) (d : I → ℂ) : Over k (mask d) := by
  intro i j
  simp only [mask,diagonal_apply]
  split_ifs <;> simp

theorem embed_mask (d : I → ℂ) :
    let e := @Subtype.val I (fun i => d i ≠ 0)
    embed e * (embed e)ᴴ = mask d := by
  intro e
  ext i j
  rw [mul_apply,mask,diagonal_apply]
  by_cases h : d i = 0
  · have hh (t : {i // d i ≠ 0}) : i ≠ e t := fun ht => t.property ((congrArg d ht.symm).trans h)
    simp [embed,hh,h]
  · rw [Fintype.sum_eq_single (⟨i,h⟩ : {i // d i ≠ 0})]
    · simp [embed,e,h,eq_comm]
    · intro t ht
      have hh : i ≠ e t := fun he => ht (Subtype.ext he.symm)
      simp [embed,hh]

variable {p : I → Sq A} [Nonempty I] {M N : Sq I}

theorem Labels.positive_rectangle (h : Labels k Γ n a p) (hq : NoQ k Γ)
    (hm : ClassicalTable k Γ n M) (hn : ClassicalTable k Γ n N)
    (w : I) (hp : ∀ i j, M w i ≠ 0 → M w j ≠ 0 → 0 < N i j)
    (x y : I) (hx : M w x ≠ 0) (hy : M w y ≠ 0) :
    N x x * N y y = N x y * N y x := by
  let J := {i // M w i ≠ 0}
  let e : J → I := Subtype.val
  have : Nonempty J := ⟨⟨x,hx⟩⟩
  have he : Function.Injective e := Subtype.val_injective
  have f := Extends.power h.over (h.rowDiag hm w) (PowerPoint.support_diag (M w)) (mask_over k _)
  have hz : Has k (arrow (label I n) (label I n) (mask (M w)) :: Γ) (label I n)
      (embed e * (embed e)ᴴ) := by
    rw [embed_mask (M w)]
    exact .named List.mem_cons_self
  obtain ⟨Δ,b,g,h₁,h₂⟩ := Extends.image f.over (embed_over k e).1 (embed_over k e).2
    (embed_frame he).eq hz
  have hd := restrict_two ((h.pairDiag hn).keep (f.trans g)) h₁ h₂
  rw [embed_kron,embed_restrict,submatrix_diagonal _ _ (he.prodMap he)] at hd
  have hu : (diagonal (flat N ∘ Prod.map e e)).PosDef :=
    posDef_diagonal_iff.mpr fun t => hp _ _ t.1.property t.2.property
  have hf := (factors_iff_minorLaw _).mp (hq (f.trans g).reach b b _ hd hu)
  let r : J := ⟨x,hx⟩
  let s : J := ⟨y,hy⟩
  simpa only [diagonal_apply_eq,Function.comp_apply,flat,Prod.map,e,r,s] using
    hf r r r r s s s s

theorem Labels.overlap (h : Labels k Γ n a p) (hq : NoQ k Γ)
    (hm : ClassicalTable k Γ n M) (hp : ∀ i j, 0 ≤ M i j)
    (w x y : I) (hx : M w x ≠ 0) (hy : M w y ≠ 0) :
    let H := Mᵀ * M
    H x x * H y y = H x y * H y x := by
  apply h.positive_rectangle hq hm (hm.transpose.mul hm) w _ x y hx hy
  intro i j hi hj
  rw [mul_apply]
  exact Finset.sum_pos' (fun r _ => mul_nonneg (hp r i) (hp r j))
    ⟨w,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (hp w i) hi.symm) (lt_of_le_of_ne (hp w j) hj.symm)⟩

end Holant

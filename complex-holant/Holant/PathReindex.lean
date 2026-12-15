import Holant.PathAtSite

/-! # A change of column indices on an incoming branch -/

open Matrix
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual

variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [DecidableEq A] [Fintype B] [Fintype C] in
theorem frame_reindex {M : Matrix A B ℂ} (h : Frame M) (e : C ≃ B) :
    Frame (M.submatrix id e) := by
  rw [frame_iff,conjTranspose_submatrix]
  exact (submatrix_mul_equiv _ _ _ (Equiv.refl _) _).trans (by rw [h.eq,submatrix_one_equiv])

omit [DecidableEq A] [Fintype B] [Fintype C] in
theorem column_reindex {M : Matrix A B ℂ} (h : ColumnFull M) (e : C ≃ B) :
    ColumnFull (M.submatrix id e) := by
  obtain ⟨L,hL⟩ := h
  exact ⟨L.submatrix e id,(submatrix_mul_equiv _ _ _ (Equiv.refl _) _).trans
    (by rw [hL,submatrix_one_equiv])⟩

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype A] in
theorem gram_reindex (M : Matrix A B ℂ) (e : C ≃ B) :
    (M.submatrix id e) * (M.submatrix id e)ᴴ = M * Mᴴ := by
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]

variable {q : Point} {k : Subfield ℂ} {Γ : Menu} [DecidableEq I] [Fintype I] {p : I → Point}
    {d : Branch k Γ q p} {s t : q.S}

def Branch.Entry.reindex (x : d.Entry t) (e : q.V s ≃ q.V t)
    (h : q.E s = (q.E t).submatrix id e) : d.Entry s where
  label := x.label
  mark := x.mark
  R := x.R.submatrix id e
  eq := by rw [h,transpose_submatrix,submatrix_mul_equiv,submatrix_id_id,x.eq]
  full := column_reindex x.full e
  sites j := by
    let B := (∀ l, Others (fun i => (p i).V (x.mark i)) j l)
    have he := gram_reindex (Join.flatten (sliceSite x.R j)) ((Equiv.refl B).prodCongr e)
    exact he.symm ▸ x.sites j

end Holant.Layout.Path

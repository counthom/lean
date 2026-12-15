import Holant.RowPartitions

/-!
# Collective support before choosing any full words
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {I A Z S : Type} [Fintype I] [DecidableEq I] {U W : I → Type}
  {w : ∀ i, Bundle (W i)} {a : Bundle A} {z : Bundle Z} {k : Subfield ℂ} {Γ : Menu}
  [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z] [∀ i, Fintype (W i)]
  {V : S → Type} [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
  {E : ∀ r, Matrix A (V r) ℂ} {f : Z → Matrix A (∀ i, W i) ℂ}

omit [Fintype A] [DecidableEq A] [DecidableEq Z] in
theorem Rows.gram (h : Rows k Γ z a w f) (s : StableCones k Γ) (e : CopyCone k Γ z) :
    SliceMap k Γ z a a (fun t => f t * (f t)ᴴ) := by
  obtain ⟨p,hp⟩ := h
  let M := fun t => (f t).submatrix id p.place.symm
  have g : SliceMap k Γ z a p.slots.dual M := by
    unfold SliceMap
    rw [Bundle.dual_dual]
    exact hp
  have he (t : Z) : M t * (M t)ᴴ = f t * (f t)ᴴ := by
    unfold M
    rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]
  have v := g.mul (g.adjoint e s) e
  simp_rw [he] at v
  exact v

def firstTests (E : ∀ r, Matrix A (V r) ℂ) (f : Z → Matrix A (∀ i, W i) ℂ) (r : S) (t : Z) :=
  restrictGate (E r) (f t * (f t)ᴴ)

omit [DecidableEq A] [DecidableEq Z] [Fintype Z] [∀ r, DecidableEq (V r)] in
theorem first_at [∀ i, Fintype (U i)] {r : S} {t : Z} {v : Matrix (V r) (∀ i, U i) ℂ}
    {L : ∀ i, Matrix (W i) (U i) ℂ}
    (h : Frame (E r)) (l : ∀ i, Frame (L i)) (e : f t = E r * v * (across L)ᵀ) :
    firstTests E f r t = v*vᴴ := by
  rw [firstTests,e,gram_in_frames _ (across_frame l),h.restrict_extend]

omit [DecidableEq A] in
theorem Rows.test (h : Rows k Γ z a w f) (l : Alphabet k Γ z) (q : SlotControl k Γ a E)
    (u : ∀ r, JointRanges (firstTests E f r)) (r : S) :
    ReversedTrace (firstTests E f r) := by
  have : Nonempty Z := z.nonempty
  have e := copies_of_alphabet l
  exact ControlTest.slices q.one e (h.gram q.stable e) u r

end Holant.Layout

import Holant.Projection
import Holant.Blocks
import Holant.Scalars

/-!
# Frames of image types

An orthogonal projection over k has an isometric splitting over k.
The proof constructs one column at a time using a positive diagonal
entry and also tracks the entries of the adjoint. No star closure of k
is needed for this particular operation.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I J : Type} {k : Subfield ℂ}
  {U : Matrix A I ℂ} {V : Matrix A J ℂ}

theorem Frame.comp [Fintype A] [Fintype I] {W : Matrix I J ℂ}
    (hu : Frame U) (hw : Frame W) : Frame (U * W) := by
  unfold Frame
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu.eq, Matrix.one_mul]
  exact hw

theorem Frame.inj [Fintype A] [Fintype I] (h : Frame U) :
    Function.Injective U.mulVec := by
  intro x y he
  have hx := congrArg Uᴴ.mulVec he
  simpa only [mulVec_mulVec, h.eq, one_mulVec] using hx

theorem Frame.proj [Fintype A] [Fintype I] (h : Frame U) : OrthProj (U * Uᴴ) := by
  exact ⟨isHermitian_mul_conjTranspose_self _, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h.eq, Matrix.one_mul]⟩

theorem Frame.left [Fintype A] [Fintype I] (h : Frame U) : U * Uᴴ * U = U := by
  rw [Matrix.mul_assoc, h.eq, Matrix.mul_one]

theorem Frame.right [Fintype A] [Fintype I] (h : Frame U) : Uᴴ * (U * Uᴴ) = Uᴴ := by
  rw [← Matrix.mul_assoc, h.eq, Matrix.one_mul]

theorem Frame.orth [Fintype A] [Fintype I] [Fintype J] (h : Frame U) (g : Frame V)
    (e : U * Uᴴ * (V * Vᴴ) = 0) : Uᴴ * V = 0 := by
  calc Uᴴ * V = Uᴴ * (U * Uᴴ * (V * Vᴴ)) * V := by
                  rw [← Matrix.mul_assoc Uᴴ, h.right, Matrix.mul_assoc, g.left]
       _ = 0 := by rw [e, Matrix.mul_zero, Matrix.zero_mul]

def appendCols (U : Matrix A I ℂ) (V : Matrix A J ℂ) : Matrix A (I ⊕ J) ℂ :=
  Matrix.of fun i => Sum.elim (U i) (V i)

theorem appendCols_gram [Fintype I] [Fintype J] :
    appendCols U V * (appendCols U V)ᴴ = U * Uᴴ + V * Vᴴ := by
  ext i j
  simp [mul_apply, Fintype.sum_sum_type, appendCols]

theorem Frame.append [Fintype A] (h : Frame U) (g : Frame V) (e : Uᴴ * V = 0) :
    Frame (appendCols U V) := by
  have e' : Vᴴ * U = 0 := by simpa using congrArg Matrix.conjTranspose e
  have hh (i j) := congrArg (fun M => M i j) h.eq
  have hg (i j) := congrArg (fun M => M i j) g.eq
  have he (i j) := congrArg (fun M => M i j) e
  have hf (i j) := congrArg (fun M => M i j) e'
  unfold Frame
  ext (i|i) (j|j)
  · simpa [appendCols, mul_apply, one_apply] using hh i j
  · simpa [appendCols, mul_apply, one_apply] using he i j
  · simpa [appendCols, mul_apply, one_apply] using hf i j
  · simpa [appendCols, mul_apply, one_apply] using hg i j

theorem Over.append (h : Over k U) (g : Over k V) : Over k (appendCols U V) := by
  rintro i (j|j)
  · exact h i j
  · exact g i j

theorem Over.append_adj (h : Over k Uᴴ) (g : Over k Vᴴ) : Over k (appendCols U V)ᴴ := by
  rintro (i|i) j
  · exact h i j
  · exact g i j

variable [Fintype A] {p P : Sq A}

theorem OrthProj.column [IsAlgClosed k] (h : OrthProj p) (hk : Over k p) (hne : p ≠ 0) :
    ∃ T : Matrix A Unit ℂ, Frame T ∧ Over k T ∧ Over k Tᴴ ∧ p * T = T := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.tr_ne hne)
  change p i i ≠ 0 at hi
  have hp : 0 < p i i := lt_of_le_of_ne h.psd.diag_nonneg hi.symm
  have hr := (Complex.pos_iff.mp hp).1
  have he : (↑(p i i).re : ℂ) = p i i := Complex.ext rfl (Complex.pos_iff.mp hp).2
  let c : ℂ := ↑(Real.sqrt (p i i).re)
  have hc : c ∈ k := sqrt_mem hr.le (by rw [he]; exact hk i i)
  have hs : star c = c := Complex.conj_ofReal _
  have hn : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hc2 : c * c = p i i := by
    unfold c
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le, he]
  let T : Matrix A Unit ℂ := Matrix.of fun j _ => p j i / c
  have co (j) (u : Unit) : Tᴴ u j = p i j / c := by
    rw [conjTranspose_apply, show T j u = _ / _ from rfl, star_div₀, h.herm.apply, hs]
  have hsq (r) : ∑ j, p r j * p j i = p r i := congrArg (fun M => M r i) h.idem
  refine ⟨T, ?_, fun _ _ => k.div_mem (hk _ _) hc, ?_, ?_⟩
  · unfold Frame
    ext u v
    rw [mul_apply]
    simp only [co, show ∀ j v, T j v = p j i / c from fun _ _ => rfl,
      div_mul_div_comm, ← Finset.sum_div, hsq, hc2, div_self hi]
    simp [one_apply, Subsingleton.elim u v]
  · intro u j
    rw [co]
    exact k.div_mem (hk _ _) hc
  · ext j u
    simp only [T, mul_apply, of_apply, ← mul_div_assoc, ← Finset.sum_div, hsq]

theorem OrthProj.frame_over [IsAlgClosed k] (p : Sq A) (h : OrthProj p) (hk : Over k p) :
    ∃ (I : Type) (_ : Fintype I) (T : Matrix A I ℂ),
      Frame T ∧ Over k T ∧ Over k Tᴴ ∧ T * Tᴴ = p := by
  by_cases hz : p = 0
  · refine ⟨Empty,inferInstance,0,?_,?_,?_,?_⟩
    · unfold Frame; ext i; exact i.elim
    · exact fun _ j => j.elim
    · exact fun i => i.elim
    · rw [Matrix.zero_mul, hz]
  obtain ⟨T,ht,kt,kt',he⟩ := h.column hk hz
  have he' : p * (T * Tᴴ) = T * Tᴴ := by rw [← Matrix.mul_assoc, he]
  have hr := h.sub ht.proj he'
  have hs : T * Tᴴ ≠ 0 := by
    intro ht0
    have := ht.left
    rw [ht0, Matrix.zero_mul] at this
    have hi := ht.eq
    rw [← this, Matrix.mul_zero] at hi
    exact zero_ne_one hi
  have hk' : Over k (p - T * Tᴴ) := fun i j => k.sub_mem (hk i j) ((kt.mul kt') i j)
  have hd := h.rank_lt hr (by rw [Matrix.mul_sub,h.idem,he']) (fun e => hs (by simpa using e))
  obtain ⟨J,_,V,hv,kv,kv',ev⟩ := frame_over (p - T * Tᴴ) hr hk'
  have eo : T * Tᴴ * (V * Vᴴ) = 0 := by
    rw [ev,Matrix.mul_sub,h.reverse ht.proj he',ht.proj.idem,sub_self]
  exact ⟨Unit ⊕ J,inferInstance,appendCols T V,ht.append hv (ht.orth hv eo),kt.append kv,
    kt'.append_adj kv',by rw [appendCols_gram,ev,add_sub_cancel]⟩
termination_by p.rank

theorem OrthProj.nonempty_frame [IsAlgClosed k] (h : OrthProj p) (hk : Over k p) (hne : p ≠ 0) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (T : Matrix A I ℂ),
      Frame T ∧ Over k T ∧ Over k Tᴴ ∧ T * Tᴴ = p := by
  obtain ⟨I,_,T,hT,kT,kT',e⟩ := h.frame_over p hk
  have hn : Nonempty I := by
    by_contra! h0
    apply hne
    rw [← e]
    ext i j
    simp [mul_apply]
  exact ⟨I,inferInstance,hn,T,hT,kT,kT',e⟩

instance complexClosed : IsAlgClosed ↥(⊤ : Subfield ℂ) :=
  IsAlgClosed.of_ringEquiv ℂ _ Subfield.topEquiv.symm

/-- An orthonormal eigenframe on the image of p. It is an analysis frame.
Only the preceding splitting was needed for naming a new type. -/
theorem OrthProj.eigenframe (h : OrthProj p) (hne : p ≠ 0) (hp : P.PosDef)
    (hc : P * p = p * P) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (T : Matrix A I ℂ) (d : I → ℂ),
      Frame T ∧ T * Tᴴ = p ∧ (∀ i, 0 < d i) ∧
        ∀ a i, (P * T) a i = T a i * d i := by
  obtain ⟨I,_,_,V,hv,_,_,ev⟩ :=
    h.nonempty_frame (k := ⊤) (fun _ _ => Subfield.mem_top _) hne
  let Z := Vᴴ * P * V
  have hz : Z.PosDef := hp.conjTranspose_mul_mul_same hv.inj
  let U : Sq I := hz.1.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hu' : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  let d : I → ℂ := fun i => ↑(hz.1.eigenvalues i)
  have he : Z = U * diagonal d * Uᴴ := hz.1.spectral_theorem
  have he' : P * V = V * Z := by
    unfold Z
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ev, ← hc, Matrix.mul_assoc,
      ← ev, hv.left]
  have hw : P * (V * U) = V * U * diagonal d := by
    rw [← Matrix.mul_assoc, he', Matrix.mul_assoc V, he, Matrix.mul_assoc _ Uᴴ,
      hu, Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨I, inferInstance, inferInstance, V * U, d, hv.comp hu, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V U, hu', Matrix.mul_one, ev]
  · intro i
    unfold d
    exact_mod_cast hz.eigenvalues_pos i
  · intro a i
    rw [hw, mul_diagonal]

end Holant

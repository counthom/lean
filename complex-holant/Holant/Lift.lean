import Holant.Support

/-!
# Lifting the block description from a pair of support spaces
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I U V : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype U] [Fintype V]

def Shape.vacuum : Shape where
  X := Empty
  S := fun _ => Unit
  U := fun _ => Unit
  V := fun _ => Unit
  s₀ _ := ()
  u₀ _ := ()
  v₀ _ := ()

def PairData.zero : PairData A B where
  d := Shape.vacuum
  L := 0
  R := 0
  left_frame := by ext i; exact Empty.elim i.1
  right_frame := by ext i; exact Empty.elim i.1
  p := fun x => Empty.elim x
  q := fun x => Empty.elim x
  r := fun x => Empty.elim x
  hp := fun x => Empty.elim x
  hq := fun x => Empty.elim x
  hr := fun x => Empty.elim x

theorem BlockForm.zero : BlockForm (0 : Sq (A × B)) := by
  let D : PairData A B := .zero
  have : IsEmpty D.d.aux := ⟨fun i => Empty.elim i.1⟩
  refine ⟨D,?_⟩
  ext i j
  simp [PairData.gate,mul_apply]

variable {E : Matrix A U ℂ} {T : Matrix B V ℂ}

def PairData.push (D : PairData U V) (he : Frame E) (ht : Frame T) : PairData A B where
  d := D.d
  L := E * D.L
  R := T * D.R
  left_frame := he.comp D.left_frame
  right_frame := ht.comp D.right_frame
  p := D.p
  q := D.q
  r := D.r
  hp := D.hp
  hq := D.hq
  hr := D.hr

theorem PairData.push_mat (D : PairData U V) (he : Frame E) (ht : Frame T) :
    (D.push he ht).mat = (E ⊗ₖ T) * D.mat := by
  unfold mat
  rw [← Matrix.mul_assoc,← mul_kronecker_mul]
  rfl

theorem BlockForm.lift {H : Sq (U × V)} (h : BlockForm H) (he : Frame E) (ht : Frame T) :
    BlockForm ((E ⊗ₖ T) * H * (E ⊗ₖ T)ᴴ) := by
  obtain ⟨D,rfl⟩ := h
  refine ⟨D.push he ht,?_⟩
  rw [PairData.gate,PairData.gate,D.push_mat]
  change _ = ((E ⊗ₖ T) * D.mat) * ((E ⊗ₖ T) * D.mat)ᴴ
  rw [conjTranspose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc]

variable {M : Matrix (A × B) I ℂ} [DecidableEq A] [DecidableEq B]

theorem BlockForm.recover {R : Sq (A × B)} (hr : R = M * Mᴴ)
    (hp : SupportProjection (marginalA (slices M)) (E * Eᴴ))
    (hq : SupportProjection (marginalB (slices M)) (T * Tᴴ))
    (he : Frame E) (ht : Frame T)
    (h : BlockForm (restrictGate (E.map star ⊗ₖ T) R)) : BlockForm R := by
  have hw := h.lift he.conjugate ht
  let W := E.map star ⊗ₖ T
  have hv : W * (Wᴴ * M) = M := slices_recover hp hq
  have hv' : (Mᴴ * W) * Wᴴ = Mᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose hv
  change BlockForm (W * (Wᴴ * R * W) * Wᴴ) at hw
  rw [hr,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc W Wᴴ,hv,
    Matrix.mul_assoc _ Mᴴ,Matrix.mul_assoc M,hv'] at hw
  rwa [hr]

theorem marginalA_ne (hn : M ≠ 0) {p : Sq A}
    (h : SupportProjection (marginalA (slices M)) p) : p ≠ 0 := by
  rintro rfl
  apply hn
  ext ⟨a,b⟩ i
  have he := marginal_right h.fixes h.hermitian i
  rw [Matrix.mul_zero] at he
  exact congrArg (fun T => T b a) he.symm

theorem marginalB_ne (hn : M ≠ 0) {q : Sq B}
    (h : SupportProjection (marginalB (slices M)) q) : q ≠ 0 := by
  rintro rfl
  apply hn
  ext ⟨a,b⟩ i
  have he := marginal_left h.fixes i
  rw [Matrix.zero_mul] at he
  exact congrArg (fun T => T b a) he.symm

omit [Fintype U] [DecidableEq A] in
theorem restrict_gram (D : Matrix A U ℂ) (N : Matrix A I ℂ) :
    restrictGate D (N * Nᴴ) = (Dᴴ * N) * (Dᴴ * N)ᴴ := by
  rw [restrictGate,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

theorem restrict_faithful [DecidableEq U] [DecidableEq V]
    {R : Sq (A × B)} (hr : R = M * Mᴴ)
    (hp : SupportProjection (marginalA (slices M)) (E * Eᴴ))
    (hq : SupportProjection (marginalB (slices M)) (T * Tᴴ))
    (he : Frame E) (ht : Frame T) :
    let S := restrictGate (E.map star ⊗ₖ T) R
    (act (transfer S)ᴴ 1).PosDef ∧ (act (transfer S) 1).PosDef := by
  dsimp only
  rw [hr,restrict_gram,transfer_gram]
  change (marginalA (slices _)).PosDef ∧ (marginalB (slices _)).PosDef
  rw [cut_marginalA hq,cut_marginalB hp]
  exact ⟨hp.faithful (marginalA_psd _) he rfl,hq.faithful (marginalB_psd _) ht rfl⟩

end Holant

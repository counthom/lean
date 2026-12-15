import Holant.Matched

/-!
# Image gates in arbitrary orthonormal coordinates

Rule 4 uses a frame over the coefficient field. It suffices to check a
positive-definite obstruction in any isometric coordinates of that image.
For a Hermitian gate, the absolute value can be tested by taking one
ordinary square and applying the positive square-root rule.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I J : Type} {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {b : Bundle B}

theorem HasMap.named {M : Matrix A B ℂ} (h : arrow a b M ∈ Γ) :
    HasMap k Γ a b M := Draw.named h

theorem Extends.image [Fintype A] [Fintype B] [Nonempty B] [DecidableEq B]
    (hg : Γ.over k) {U : Matrix A B ℂ} {V : Matrix B A ℂ}
    (hu : Over k U) (hv : Over k V) (hr : V * U = 1) (h : Has k Γ a (U * V)) :
    ∃ (Δ : Menu) (c : Bundle B), Extends k Γ Δ ∧ HasMap k Δ a c U ∧ HasMap k Δ c a V := by
  obtain ⟨n,hn⟩ := Γ.fresh_exists
  refine ⟨_, .atom B n true, ⟨(Reach.start hg).next (.image a n hn U V hr h) ?_,
    List.subset_append_right _ _⟩,.named List.mem_cons_self,.named (.tail _ List.mem_cons_self)⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact fun i => hu i.1 i.2
  rcases List.mem_cons.mp ht with rfl|ht
  · exact fun i => hv i.1 i.2
  exact hg _ ht

variable [Fintype A] [Fintype B]

theorem Extends.imageFrame [IsAlgClosed k] (hg : Γ.over k)
    {p : Sq A} (h : Has k Γ a p) (hp : OrthProj p) (hn : p ≠ 0) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (E : Matrix A J ℂ)
      (Δ : Menu) (c : Bundle J), Frame E ∧ E * Eᴴ = p ∧ Extends k Γ Δ ∧
        HasMap k Δ a c E ∧ HasMap k Δ c a Eᴴ := by
  obtain ⟨J,f,n,E,he,hu,hv,hr⟩ := hp.nonempty_frame (h.over hg) hn
  obtain ⟨Δ,c,hd⟩ := Extends.image (a := a) hg hu hv he.eq (by rwa [hr])
  exact ⟨J,f,n,E,Δ,c,he,hr,hd⟩

theorem Frame.change [Fintype J] {E : Matrix A B ℂ} {T : Matrix A J ℂ}
    (_he : Frame E) (ht : Frame T) (h : E * Eᴴ = T * Tᴴ) : Frame (Eᴴ * T) := by
  unfold Frame
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc E,h,
    ht.left,ht.eq]

def restrictGate (E : Matrix A B ℂ) (M : Sq A) : Sq B := Eᴴ * M * E

theorem restrict_change [Fintype J] {E : Matrix A B ℂ} {T : Matrix A J ℂ}
    (ht : Frame T) (h : E * Eᴴ = T * Tᴴ) (M : Sq A) :
    restrictGate (Eᴴ * T) (restrictGate E M) = restrictGate T M := by
  unfold restrictGate
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Matrix.mul_assoc Tᴴ E,h,ht.right,Matrix.mul_assoc _ E Eᴴ,
    h,Matrix.mul_assoc _ (T * Tᴴ),ht.left]

theorem Frame.restrict_square [DecidableEq A] [DecidableEq B] {E : Matrix A B ℂ} (he : Frame E) (M : Sq B) :
    (restrictGate Eᴴ M) ^ 2 = restrictGate Eᴴ (M ^ 2) := by
  unfold restrictGate
  simp only [conjTranspose_conjTranspose,sq]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ,← Matrix.mul_assoc Eᴴ,he.eq,Matrix.one_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc E M M]

omit [Fintype A] in
theorem Frame.range_kron [Fintype J] {E : Matrix A B ℂ} {T : Matrix A J ℂ} (h : E * Eᴴ = T * Tᴴ)
    : (E ⊗ₖ E) * (E ⊗ₖ E)ᴴ = (T ⊗ₖ T) * (T ⊗ₖ T)ᴴ := by
  rw [conjTranspose_kronecker,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,h]

theorem restrict_product {H : Sq (A × B)} (h : Factors (A := A) (B := B) (R := ℂ) H)
    (E : Matrix A I ℂ) (T : Matrix B J ℂ) :
    Factors (A := I) (B := J) (R := ℂ) (restrictGate (E ⊗ₖ T) H) := by
  obtain ⟨L,R,rfl⟩ := (kronecker_iff_minors H).mpr ((factors_iff_minorLaw _).mp h)
  rw [restrictGate,kronecker,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul]
  exact ⟨Eᴴ * L * E,Tᴴ * R * T,fun _ _ _ _ => rfl⟩

omit [Fintype B] in
theorem Has.compress {M : Sq A} {E : Matrix A B ℂ}
    (h : Has k Γ a M) (hu : HasMap k Γ a b E) (hv : HasMap k Γ b a Eᴴ) :
    Has k Γ b (restrictGate E M) := (hv.mul h).mul hu

omit [Fintype B] in
theorem restrict_two {M : Sq (A × A)} {E : Matrix A B ℂ}
    (h : Has k Γ (a ⊙ₕ a) M) (hu : HasMap k Γ a b E) (hv : HasMap k Γ b a Eᴴ) :
    Has k Γ (b ⊙ₕ b) (restrictGate (E ⊗ₖ E) M) :=
  h.compress (Draw.tensorMap hu hu) (by rw [conjTranspose_kronecker]; exact Draw.tensorMap hv hv)

theorem NoQ.testSquare [DecidableEq B] [IsAlgClosed k] [Nonempty B]
    (hg : Γ.over k) (hq : NoQ k Γ) {E : Matrix A B ℂ} {H : Sq (A × A)}
    (he : Frame E) (hp : Has k Γ a (E * Eᴴ)) (h : Has k Γ (a ⊙ₕ a) H)
    {G : Sq (B × B)} (hg' : G.PosDef)
    (hs : restrictGate (E ⊗ₖ E) H ^ 2 = G ^ 2) :
    Factors (A := B) (B := B) (R := ℂ) G := by
  have ho : OrthProj (E * Eᴴ) :=
    ⟨isHermitian_mul_conjTranspose_self _,by rw [← Matrix.mul_assoc,he.left]⟩
  have hn : E * Eᴴ ≠ 0 := by
    intro hz
    have hh := he.left
    rw [hz,Matrix.zero_mul] at hh
    have hw := he.eq
    rw [← hh,Matrix.mul_zero] at hw
    exact zero_ne_one hw
  obtain ⟨J,f,n,T,Δ,c,ht,et,r,hu,hv⟩ := Extends.imageFrame hg hp ho hn
  have hu' := he.change ht et.symm
  have hv' := ht.change he et
  let W := (Eᴴ * T) ⊗ₖ (Eᴴ * T)
  have hw : Frame W := hu'.kron hu'
  have ew : (E ⊗ₖ E)ᴴ * (T ⊗ₖ T) = W := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul]
  have hw' : Frame Wᴴ := by
    unfold W
    rw [conjTranspose_kronecker,conjTranspose_mul,conjTranspose_conjTranspose]
    exact hv'.kron hv'
  have hs' : restrictGate (T ⊗ₖ T) H ^ 2 = (restrictGate W G)^2 := by
    rw [← restrict_change (ht.kron ht) (Frame.range_kron et.symm) H,ew,
      ← conjTranspose_conjTranspose W,hw'.restrict_square,hw'.restrict_square,hs]
  have ht' := restrict_two (h.keep r) hu hv
  have hh : Has k Δ (c ⊙ₕ c) (restrictGate W G ^ 2) :=
    hs' ▸ Has.pow ht' (by decide : 0 < 2)
  have hp' : (restrictGate W G).PosDef := hg'.conjTranspose_mul_mul_same hw.inj
  have rx := r.reach.sqrt hh (hp'.posSemidef.pow 2)
  rw [CFC.sqrt_sq _ hp'.posSemidef.nonneg] at rx
  have hf := hq rx c c _ (.named List.mem_cons_self) hp'
  have hy := restrict_product hf (Tᴴ * E) (Tᴴ * E)
  have ew' : (Tᴴ * E) ⊗ₖ (Tᴴ * E) = Wᴴ := by
    simp only [W,conjTranspose_kronecker,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [ew',restrictGate,restrictGate,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,show W * Wᴴ = 1 by simpa only [conjTranspose_conjTranspose] using hw'.eq,
    Matrix.one_mul,Matrix.mul_assoc,
    show W * Wᴴ = 1 by simpa only [conjTranspose_conjTranspose] using hw'.eq,Matrix.mul_one] at hy
  exact hy
end Holant

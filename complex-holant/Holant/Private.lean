import Holant.Swap

/-!
# Return on a single multiplicity space

Every matrix block with the same sector on both sides carries the same
operator on its two private indices. Its powers converge to a line with
positive-definite factors.
-/

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

omit [Fintype B] in
theorem restrict_herm (E : Matrix A B ℂ) {T : Sq A} (h : T.IsHermitian) :
    (restrictGate E T).IsHermitian := by
  unfold restrictGate IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.eq,Matrix.mul_assoc]

theorem restrict_star (E : Matrix A B ℂ) {T : Sq (A × A)} (h : StarPreserving star T) :
    StarPreserving star (restrictGate (sandwich E) T) := by
  apply (realign_hermitian_iff _ _).mp
  have he := restrict_herm (E ⊗ₖ E) (realigned_herm h)
  rw [restrict_realigned] at he
  exact fun i j => congrArg (fun M => M i j) he.eq

theorem restrict_outer (E : Matrix A B ℂ) (X Y : Sq A) :
    restrictGate (sandwich E) (outer X Y) = outer (restrictGate E X) (restrictGate E Y) := by
  rw [restrictGate,mul_outer,outer_mul,sandwich_adj,act_sandwich,act_sandwich,
    conjTranspose_conjTranspose]
  rfl

theorem restrict_frame {E : Matrix A B ℂ} (h : Frame E) (X : Sq B) :
    restrictGate E (E * X * Eᴴ) = X := by
  simp only [restrictGate,← Matrix.mul_assoc,h.eq,Matrix.one_mul]
  rw [Matrix.mul_assoc,h.eq,Matrix.mul_one]

omit [Fintype B] in
theorem restrict_cts (E : Matrix A B ℂ) : Continuous (restrictGate E) := by
  unfold restrictGate
  fun_prop

variable {F : I → Matrix B A ℂ} {P : Sq A} {Q : Sq B}

theorem Paired.gram_left {X : Sq A} {Y : Sq B} (h : Paired F X Y) (Z : Sq A) :
    act (gramOp F) (X * Z) = X * act (gramOp F) Z := by
  rw [gramOp,act_mul,act_mul,h.left,h.left_adjoint]

theorem Paired.gram_right {X : Sq A} {Y : Sq B} (h : Paired F X Y) (Z : Sq A) :
    act (gramOp F) (Z * X) = act (gramOp F) Z * X := by
  rw [gramOp,act_mul,act_mul,h.right,h.right_adjoint]

variable [DecidableEq A] [DecidableEq B] {d : SectorAtoms F P Q}

namespace Coordinates

variable (c : Coordinates d)

abbrev base (x) := c.left x (d.s₀ x)
def localOp (x : d.X) : Sq (c.U x × c.U x) := restrictGate (sandwich (c.base x)) (gramOp F)

theorem local_herm (x) : (c.localOp x).IsHermitian :=
  restrict_herm _ (gramOp_psd F).isHermitian

theorem local_star (x) : StarPreserving star (c.localOp x) :=
  restrict_star _ (gramOp_preserves F)

theorem transport (x i j) (Z : Sq (c.U x)) :
    act (gramOp F) (c.left x i * Z * (c.left x j)ᴴ) =
      c.left x i * act (c.localOp x) Z * (c.left x j)ᴴ := by
  let s := d.s₀ x
  have he : c.left x i * Z * (c.left x j)ᴴ =
      (c.left x i * (c.left x s)ᴴ) * (c.left x s * Z * (c.left x s)ᴴ) *
        (c.left x s * (c.left x j)ᴴ) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc (c.left x i) (c.left x s)ᴴ, (c.frameL _ _).eq,Matrix.mul_one,
      Matrix.mul_assoc _ (c.left x s)ᴴ,(c.frameL _ _).eq,Matrix.mul_one]
  rw [localOp,restrict_sandwich,he,(c.units _ _ _).gram_right,(c.units _ _ _).gram_left]
  simp only [base,s,Matrix.mul_assoc]

theorem transport_pow (x i j) (n : ℕ) (Z : Sq (c.U x)) :
    act (gramOp F ^ n) (c.left x i * Z * (c.left x j)ᴴ) =
      c.left x i * act (c.localOp x ^ n) Z * (c.left x j)ᴴ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',act_mul (gramOp F),act_mul (c.localOp x),ih,c.transport]

theorem local_pow (x) (n : ℕ) :
    c.localOp x ^ n = restrictGate (sandwich (c.base x)) (gramOp F ^ n) := by
  apply super_ext
  intro Z
  rw [restrict_sandwich,c.transport_pow]
  exact (restrict_frame (c.frameL _ _) _).symm

theorem local_top (x) :
    restrictGate (sandwich (c.base x)) c.top = line (c.D x) ((c.z x)⁻¹ • c.D x) := by
  have he (y i j) :
      restrictGate (sandwich (c.base x)) ((c.z y)⁻¹ • outer (c.v y i j) (c.v y i j)) =
        (c.z y)⁻¹ • outer (restrictGate (c.base x) (c.v y i j))
          (restrictGate (c.base x) (c.v y i j)) := by
    rw [← restrict_outer]
    unfold restrictGate
    rw [Matrix.mul_smul,Matrix.smul_mul]
  have hz (y i j) (h : (⟨x,d.s₀ x⟩ : Sigma d.S) ≠ ⟨y,i⟩ ∨
      (⟨y,j⟩ : Sigma d.S) ≠ ⟨x,d.s₀ x⟩) :
      restrictGate (c.base x) (c.v y i j) = 0 := by
    unfold restrictGate base v
    rcases h with h|h
    · simp only [← Matrix.mul_assoc,c.orthL _ _ _ _ h,Matrix.zero_mul]
    · simp only [Matrix.mul_assoc,c.orthL _ _ _ _ h,Matrix.mul_zero]
  have hd {J : Type} [Fintype J] (g : J → Sq (A × A)) :
      restrictGate (sandwich (c.base x)) (∑ i, g i) =
        ∑ i, restrictGate (sandwich (c.base x)) (g i) := by
    simp only [restrictGate,Matrix.mul_sum,Matrix.sum_mul]
  simp only [top,hd,he]
  have h0 : outer (0 : Sq (c.U x)) (0 : Sq (c.U x)) = 0 := by simp [outer]
  rw [Fintype.sum_eq_single x]
  · rw [Fintype.sum_eq_single (d.s₀ x)]
    · rw [Fintype.sum_eq_single (d.s₀ x)]
      · rw [v,restrict_frame (c.frameL _ _)]
        have hh := (c.D_pos x).isHermitian
        ext ⟨i,j⟩ ⟨k,l⟩
        change (c.z x)⁻¹ * (c.D x i j * star (c.D x k l)) =
          c.D x i j * ((c.z x)⁻¹ * c.D x l k)
        rw [show star (c.D x k l) = c.D x l k from congrArg (fun M => M l k) hh.eq]
        ring
      · intro j hj
        rw [hz _ _ _ (.inr (by simpa using hj)),h0,smul_zero]
    · intro i hi
      exact Finset.sum_eq_zero fun j _ => by
        rw [hz _ _ _ (.inl (by simpa using hi.symm)),h0,smul_zero]
  · intro y hy
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [hz _ _ _ (.inl (by simp [hy.symm])),h0,smul_zero]

theorem local_limit (x) :
    Tendsto (fun n : ℕ => c.localOp x ^ n) atTop (𝓝 (line (c.D x) ((c.z x)⁻¹ • c.D x))) := by
  rw [← c.local_top]
  simp only [c.local_pow]
  exact (restrict_cts _).continuousAt.tendsto.comp c.limit.1

end Coordinates
end Holant

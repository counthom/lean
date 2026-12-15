import Holant.JointOrbit
import Holant.CutMove

/-!
# Necessity of (H) on the entire joint closure

The tuple of an idempotent and a two-wire gate can be a joint limit
under arbitrary simultaneous changes of coordinates. One exponent
works for every such tuple. In an orthogonal image this excludes the
positive nonproduct squares of the three-group argument.
-/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical Words Replica Interaction Joint

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {P : Sq A} {M : Sq (A × A)}

theorem Joint.poly_test (A : Type) [Fintype A] [DecidableEq A] (n : ℕ) :
    PolyFn id (fun x : Pair A → ℂ =>
      (complete (Jets.block x) (second x)).det *
        Interaction.delta ((Interaction.cut (Jets.block x) (second x))^n)) := by
  have hp : Residual.PolynomialMap id entries (fun x : Pair A → ℂ => Jets.block x) :=
    fun i => PolyFn.var (id : (Pair A → ℂ) → _) (.inl i)
  have hy : Residual.PolynomialMap id entries (second (A := A)) :=
    fun i => PolyFn.var (id : (Pair A → ℂ) → _) (.inr i)
  have hk := poly_square hp
  have hc : Residual.PolynomialMap id entries
      (fun x : Pair A → ℂ => Interaction.cut (Jets.block x) (second x)) := poly_mul (poly_mul hk hy) hk
  apply PolyFn.mul _ (poly_delta n hc)
  apply PolyFn.det
  intro i j
  exact PolyFn.add (hc (i,j)) ((PolyFn.const _ ((1 : Sq (A × A)) i j)).sub (hk (i,j)))

theorem JointLimit.passes_of {n : ℕ} (h : JointLimit k Γ a P M) (he : IsIdempotentElem P)
    (test : ∀ D, ConeMap k Γ a a D → IsIdempotentElem D → ∀ X,
      ConeMap k Γ (a ⊙ₕ a) (a ⊙ₕ a) X → passes n D X) : passes n P M := by
  rw [passes_iff_eq]
  apply (poly_test A n).zero (h.projected he)
  rintro _ ⟨z,⟨hz,hp⟩,rfl⟩
  have hu : IsIdempotentElem (dual z * first z * basis z) := by
    rw [IsIdempotentElem,← sq,pow_sim (mul_eq_one_comm.mp hz.1),sq,hp.eq]
  exact (passes_iff_eq _ _ _).mp (passes_sim hz.1 (first z) (gate z) _
    (test _ hz.2.1 hu _ hz.2.2))

variable [IsAlgClosed k] [ConjField k]

theorem NoQ.supported_test (hq : NoQ k Γ) (hg : Γ.over k) (a : Bundle A) :
    ∃ m : ℕ, 0 < m ∧ ∀ n, 0 < n → m ∣ n →
      ∀ P M, JointLimit k Γ a P M → IsIdempotentElem P → passes n P M := by
  obtain ⟨m,hm,ht⟩ := hq.uniform_supported hg a
  exact ⟨m,hm,fun n hn hd _ _ h hp => h.passes_of hp (ht n hn hd)⟩

theorem NoQ.supported_product [Nonempty B] (hq : NoQ k Γ) (hg : Γ.over k)
    {E : Matrix A B ℂ} {F : Matrix B A ℂ} (h : JointLimit k Γ a (E*F) M) (he : F*E = 1)
    {r : ℕ} (hr : 0 < r)
    (hd : (((F ⊗ₖ F)*M*(E ⊗ₖ E))^r).PosDef) :
    Factors (A := B) (B := B) (R := ℂ) (((F ⊗ₖ F)*M*(E ⊗ₖ E))^r) := by
  obtain ⟨m,hm,ht⟩ := hq.supported_test hg a
  have hp : IsIdempotentElem (E*F) := by
    rw [IsIdempotentElem,Matrix.mul_assoc,← Matrix.mul_assoc F,he,Matrix.one_mul]
  have hi := ht (r*m) (Nat.mul_pos hr hm) (dvd_mul_left _ _) _ _ h hp
  rw [passes_iff he _ (Nat.mul_pos hr hm),pow_mul] at hi
  have hu := hd.isUnit
  rw [isUnit_iff_isUnit_det,det_pow,isUnit_iff_ne_zero] at hu
  apply (test hd hm).mp
  apply hi
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro he
  exact hu (by rw [he,zero_pow hr.ne'])

end Holant

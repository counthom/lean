import Holant.CopyExtension
import Holant.Encode

/-!
# Realizing the trace iteration by contractions in diagram cones
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica

variable {A B D : Type} {a : Bundle A} {b : Bundle B} {d : Bundle D}
  {Γ : Menu} {k : Subfield ℂ}

theorem ConeMap.transpose {M : Matrix A B ℂ} (h : ConeMap k Γ a b M) :
    ConeMap k Γ b.dual a.dual Mᵀ := by
  unfold ConeMap at *
  rw [Bundle.dual_dual]
  exact (h.perm (.comm _ _)).same (fun _ => rfl)

def ConeFamily (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (d : Bundle D) (F : A → Sq D) :=
  InCone k Γ (a ⊙ₕ d ⊙ₕ d.dual) (fun z => F z.1 z.2.1 z.2.2)

variable [Fintype D] {F : A → Sq D} {G : B → Sq D}

theorem ConeFamily.product (h : ConeFamily k Γ a d F) (g : ConeFamily k Γ b d G) :
    ConeFamily k Γ (a ⊙ₕ b) d (fun z => F z.1 * G z.2) := by
  unfold ConeFamily at *
  have p := h.perm (.symm (.assoc a d d.dual))
  have q := g.perm (((Bundle.Perm.assoc b d d.dual).symm.trans
    (.prod (.comm b d) (.refl d.dual))).trans (.assoc d b d.dual))
  exact ((p.join (i := d) q).interchange).same (fun _ => rfl)

theorem ConeFamily.trace (h : ConeFamily k Γ a d F) :
    InCone k Γ a (fun i => (F i).trace) := by
  unfold ConeFamily at h
  exact (InCone.trace (a := a) (i := d) h).same (fun _ => rfl)

open Jets Jets.Multiplication Jets.Pattern

variable {T : Letters A ℂ} {M : ProductMap A} {C : Sq A}

theorem ConeMap.family (h : ConeMap k Γ a (a ⊙ₕ a) (Pattern.tensor T)) :
    ConeFamily k Γ a.dual a T := by
  unfold ConeMap at h
  rw [Bundle.dual_pair] at h
  exact (h.perm (((Bundle.Perm.assoc _ _ _).symm.trans
    (.prod (.comm _ _) (.refl _))).trans (.assoc _ _ _))).same (fun _ => rfl)

variable [Fintype A]

theorem ConeMap.gram (h : ConeMap k Γ a (a ⊙ₕ a) (Pattern.tensor T)) :
    ConeMap k Γ a.dual a (Multiplication.gram T) := by
  unfold ConeMap
  exact (h.family.product h.family).trace.same (fun _ => rfl)

theorem ConeMap.cube (h : ConeMap k Γ a (a ⊙ₕ a) (Pattern.tensor T)) :
    ConeMap k Γ a.dual (a ⊙ₕ a) (Pattern.tensor (Multiplication.cube T)) := by
  unfold ConeMap
  rw [Bundle.dual_pair]
  apply (h.family.product (h.family.product h.family)).trace.same
  rintro ⟨j,i,u⟩
  exact trace_mul_comm (T j) (T i * T u)

variable [DecidableEq A]

theorem ConeMap.advance (h : ConeMap k Γ a (a ⊙ₕ a) (Pattern.tensor T))
    (c : ConeMap k Γ a a.dual C) (n : ℕ) :
    ConeMap k Γ a (a ⊙ₕ a) (Pattern.tensor (Multiplication.advance C T n)) := by
  have he : Pattern.tensor (Multiplication.advance C T n) = (C * Multiplication.gram T)^n * C * Pattern.tensor (Multiplication.cube T) := by
    ext j ⟨i,u⟩
    rfl
  rw [he]
  cases n with
  | zero => rw [pow_zero,Matrix.one_mul]; exact c.mul h.cube
  | succ n => exact (((c.mul h.gram).pow n).mul c).mul h.cube

theorem ConeMap.sequence (h : ConeMap k Γ a (a ⊙ₕ a) (Pattern.tensor T))
    (c : ConeMap k Γ a a.dual C) (l : List ℕ) :
    ConeMap k Γ a (a ⊙ₕ a) (Pattern.tensor (Multiplication.sequence C T l)) := by
  induction l generalizing T with
  | nil => exact h
  | cons n l ih => exact ih (h.advance c n)

omit [DecidableEq A] in
theorem ConeMap.cut {P : Sq A} (p : ConeMap k Γ a a P)
    (h : ConeMap k Γ a (a ⊙ₕ a) M) (c : ConeMap k Γ a a.dual C) :
    ConeMap k Γ a (a ⊙ₕ a) (change P P M) ∧ ConeMap k Γ a a.dual (cupChange P C) :=
  ⟨(p.mul h).mul (p.kron p),(p.mul c).mul p.transpose⟩

end Holant.Replica

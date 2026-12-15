import Holant.CentralFront
import Holant.ResidualOptimum

/-!
# The one- and two-copy control test at a target

The target and the physical menu may have quite different names.
The test treats a coded family as a single joint object.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Replica Residual Reversed Tower

variable {A D I B Z : Type} {V : I → Type} {k k' : Subfield ℂ}
  {Γ Δ : Menu} {a b : Bundle A} {d : Bundle D} {z : Bundle Z}
  [Fintype A] [∀ t, Fintype (V t)]
  {E : ∀ t, Matrix A (V t) ℂ}

def blocksOf (E : ∀ t, Matrix A (V t) ℂ) (F : B → Sq A) (i : B) : Blocks V :=
  fun t => restrictGate (E t) (F i)

variable [∀ t, DecidableEq (V t)]

def ControlTest (k : Subfield ℂ) (Γ : Menu) (a : Bundle A)
    (E : ∀ t, Matrix A (V t) ℂ) : Prop :=
  ∀ {D B : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Nonempty B]
    (d : Bundle D) (J : Matrix D B ℂ) (L : Matrix B D ℂ) (F : B → Sq A),
    LabelCode k Γ d J L → Coded k Γ d L a F →
    (∀ t, JointRanges (fun i => restrictGate (E t) (F i))) →
    ∀ t, ReversedTrace (fun i => restrictGate (E t) (F i))

variable [Fintype I] [∀ t, Nonempty (V t)]

omit [Fintype I] in
theorem Tower.AllReversed.controls [DecidableEq A] {P : I → Sq A} {c : Cuts A V}
    (h : AllReversed k Γ a P) (e : CutBasis P c) (s : StableCones k' Δ)
    (r : ∀ {D B : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Nonempty B]
      (d : Bundle D) (J : Matrix D B ℂ) (L : Matrix B D ℂ) (F G : B → Sq A),
      LabelCode k' Δ d J L → Coded k' Δ d L b F → Coded k' Δ d L b G →
      ∃ u : Bundle D, Encoded k Γ u a c J L (blocksOf E F) (blocksOf E G)) :
    ControlTest k' Δ b E := by
  intro D B _ _ _ _ _ d J L F l g u t
  obtain ⟨v,hv⟩ := r d J L F _ l g (g.adjoint l s)
  have he : blocksOf E (fun i => (F i)ᴴ) = adjoints (blocksOf E F) := by
    funext i j
    simp only [blocksOf,adjoints,restrictGate,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [he] at hv
  exact (h c e D B v J L _ _ l.retract hv).on_block u t

variable [Fintype Z] [DecidableEq Z] [Nonempty Z]

omit [Fintype I] [Nonempty Z] in
theorem Replica.CopyCone.label_code (h : CopyCone k Γ z) :
    LabelCode k Γ z (1 : Sq Z) 1 := by
  refine ⟨Matrix.one_mul _,by rw [Matrix.one_mul]; exact h.wire,?_,?_,?_⟩
  · rw [Jets.Pattern.change,Matrix.one_mul,one_kronecker_one,Matrix.mul_one]
    unfold ConeMap
    rw [Bundle.dual_pair]
    apply InCone.same (h true false false)
    rintro ⟨i,j,l⟩
    by_cases g : i = j <;> by_cases q : i = l <;>
      simp [Jets.Pattern.tensor,Jets.Multiplication.copy,trip,diagonal_apply,g,q]
  · rw [Jets.Pattern.cupChange,Matrix.one_mul,transpose_one,Matrix.one_mul]
    unfold ConeMap
    rw [Bundle.dual_dual]
    exact (h.two true true).same (by intro i; simp [delta,one_apply])
  · rw [Matrix.mul_one]
    exact (h.two false false).same (by intro i; simp [delta,one_apply])

omit [Fintype I] [∀ t, Nonempty (V t)] in
theorem ControlTest.slices (h : ControlTest k Γ a E) (e : CopyCone k Γ z)
    {F : Z → Sq A} (g : SliceMap k Γ z a a F)
    (u : ∀ t, JointRanges (fun i => restrictGate (E t) (F i))) (t : I) :
    ReversedTrace (fun i => restrictGate (E t) (F i)) := by
  apply h _ _ _ F e.dual.label_code _ u t
  unfold Coded
  have he : readLabel (1 : Sq Z) F = F := by
    funext i
    simp [readLabel,one_apply,ite_smul]
  rw [he,Bundle.dual_dual]
  exact g

end Holant

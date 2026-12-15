import Holant.ActiveFrame

/-!
# The stable projector has exactly the desired image at the limit

The return may have an oblique kernel. On the active part it acts
invertibly, so the positive-power projector fixes the active frame.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    {M : Matrix A B ℂ} {F : Matrix A C ℂ}

structure Aligned (Q : Sq A) (F : Matrix A C ℂ) : Prop where
  frame : Frame F
  fixes : Q * F = F
  image : F * Fᴴ * Q = Q

omit [DecidableEq B] in
theorem ActiveFrame.aligned {Q : Sq A} {L : Matrix B A ℂ} (h : ActiveFrame M F)
    (u : IsUnit (Fᴴ * (M * L) * F)) (g : StableProjector (M * L) Q) : Aligned Q F := by
  let T := M * L
  let U := Fᴴ * T * F
  have he : F * Fᴴ * T = T := by rw [show T = M * L from rfl,← Matrix.mul_assoc,h.fixes]
  have e (n : ℕ) : T ^ n * F = F * U ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Matrix.mul_assoc,ih,pow_succ',← Matrix.mul_assoc,← Matrix.mul_assoc]
      have hU : F * U = T * F := by
        rw [show U = Fᴴ * T * F from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,he]
      rw [hU]
  obtain ⟨n,f⟩ := g.stable
  obtain ⟨r,B,b,_⟩ := f (n+1) (Nat.le_succ _)
  change Q * T ^ (n + 1) = T ^ (n + 1) at r
  change Q = T ^ (n + 1) * B at b
  refine ⟨h.frame,?_,?_⟩
  · have t : IsUnit (U ^ (n+1)) := u.pow _
    apply_fun (fun X => X * F) at r
    simp only [Matrix.mul_assoc,e] at r
    have hu := (isUnit_iff_isUnit_det _).mp t
    have a := congrArg (fun X => X * (U ^ (n+1))⁻¹) r
    simpa only [Matrix.mul_assoc,mul_nonsing_inv _ hu,Matrix.mul_one] using a
  rw [b,pow_succ',← Matrix.mul_assoc,← Matrix.mul_assoc,he]

omit [DecidableEq A] in
theorem Aligned.split {Q : Sq A} (h : Aligned Q F) :
    Fᴴ * Q * F = 1 ∧ F * (Fᴴ * Q) = Q := by
  rw [Matrix.mul_assoc,h.fixes,h.frame.eq,← Matrix.mul_assoc,h.image]
  exact ⟨rfl,rfl⟩

omit [DecidableEq A] in
theorem Aligned.ne [Nonempty C] {Q : Sq A} (h : Aligned Q F) : Q ≠ 0 := by
  intro t
  have e := h.split.1
  rw [t,Matrix.mul_zero,Matrix.zero_mul] at e
  exact zero_ne_one e

end Holant.Layout.Compression

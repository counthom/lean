import Holant.LiftWords

/-!
# The fixed support lemma

No physical names for either of the two ends of the factorization are
assumed. It suffices that the supported operators themselves are diagrams.
-/

open Matrix
noncomputable section
namespace Holant.Words
open Classical

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {J : Matrix A B ℂ} {L : Matrix B A ℂ}
  {D : Set (Sq B)} {X Y : Sq A} {M N : Sq B}

theorem fixed_support (he : L*J = 1)
    (h : ∀ M ∈ D, Has k Γ a (J*M*L) ∧ IsUnit M)
    (hn : N ∈ cone D) (ho : Over k (J*N*L)) : Admits k Γ a a (J*N*L) := by
  let S : Set (Sq B) := {M | Has k Γ a (J*M*L) ∧ IsUnit M}
  have hh : N ∈ cone S := cone_of hn (fun M hm => actual (h M hm))
  have hd : ∀ M ∈ S, ∀ P ∈ S, M*P ∈ S := by
    intro M hm P hp
    have hu := HasMap.mul hm.1 hp.1
    have hx : J * M * L * (J * P * L) = J * (M * P) * L := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ L J,he,
        Matrix.mul_one,Matrix.mul_assoc J]
    rw [hx] at hu
    exact ⟨hu,hm.2.mul hp.2⟩
  have hi : ∀ M ∈ S, IsUnit M := fun _ hm => hm.2
  have hu := uniform_compression (Γ := Γ) (a := a) (k := k) J L (D := S) (fun M hm =>
    ⟨_,hm.1,by rw [Matrix.mul_assoc _ _ J,Matrix.mul_assoc _ L J,he,
      Matrix.mul_one,← Matrix.mul_assoc,he,Matrix.one_mul]⟩) hi
  obtain ⟨U,hU⟩ := cone_nonempty hh
  obtain ⟨u,rfl⟩ := hi U hU
  have hf := cone_mul hd hh (cone_inverse hd u hU)
  have he' : J*(N*(↑u⁻¹ : Sq B))*((↑u : Sq B)*L) = J*N*L := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (↑u⁻¹ : Sq B),Units.inv_mul,Matrix.mul_one]
  rw [← he'] at ho ⊢
  refine lift_cone hd hi hu ?_ (by rw [← Matrix.mul_assoc]; exact hU.1) hf ho
  exact fun M hm => ⟨_,hm.1,by rw [Matrix.mul_assoc,he,Matrix.mul_one]⟩

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem restrict_closure {T : Set (Sq A)} (hg : X ∈ cone T)
    (hs : ∀ Y ∈ T, L*Y*J ∈ D) : L*X*J ∈ cone D := by
  refine zClosure_map (F := fun Y => L*Y*J) (c := entries) (d := entries)
    (Residual.compression_polynomial L J) hg ?_
  rintro _ ⟨c,Y,hy,rfl⟩
  rw [Matrix.mul_smul,Matrix.smul_mul]
  exact scaled (hs Y hy) c

theorem fixed (he : L*J = 1) {T : Set (Sq A)}
    (ht : ∀ Y ∈ T, Has k Γ a Y ∧ Y = J*(L*Y*J)*L ∧ IsUnit (L*Y*J))
    (hx : X ∈ cone T) (ho : Over k X) : Admits k Γ a a X := by
  have hr : X = J*(L*X*J)*L := by
    suffices X = (J*L)*X*(J*L) by simpa only [Matrix.mul_assoc] using this
    ext i j
    refine PolyFn.equal (PolyFn.var entries (i,j))
      (g := fun Y => ((J*L)*Y*(J*L)) i j)
      (Residual.compression_polynomial (J*L) (J*L) (i,j)) hx ?_
    rintro _ ⟨z,Y,hy,rfl⟩
    have hh : z • Y = J*L*(z • Y)*(J*L) := by
      rw [Matrix.mul_smul,Matrix.smul_mul]
      exact congrArg (z • ·) (by simpa only [Matrix.mul_assoc] using (ht Y hy).2.1)
    exact congrArg (fun M => M i j) hh
  let D := (fun Y => L*Y*J) '' T
  have hu : ∀ M ∈ D, Has k Γ a (J*M*L) ∧ IsUnit M := by
    rintro _ ⟨Y,hy,rfl⟩
    obtain ⟨h,h',h''⟩ := ht Y hy
    exact ⟨by rw [← h']; exact h,h''⟩
  rw [hr] at ho ⊢
  exact fixed_support he hu (restrict_closure hx (fun _ hy => Set.mem_image_of_mem _ hy)) ho

end Holant.Words

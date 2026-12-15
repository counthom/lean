import Holant.WordBound

/-!
# A fixed string up to an initial letter

One string of variable powers suffices. The initial letter may depend
on the point. In particular every represented word is nonempty even
when all its variable exponents are zero.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant.Words
open Classical

variable {A : Type} [Fintype A] [DecidableEq A] {D S : Set (Sq A)}
  {m : ℕ} {w : Word A} {X : Sq A}

theorem prime_word (hd : ∀ X ∈ D, ∀ Y ∈ D, X*Y ∈ D) (hm : 0 < m)
    (hw : ∀ X ∈ cone D, X^m ∈ wordClosure w) (ho : 1 ∈ wordClosure w)
    (hs : PrimeSet entries S) (hi : 1 ∈ S) (hc : S ⊆ cone D) :
    S ⊆ wordClosure w := by
  intro X hx p hp
  refine hs.power_test hi hm p (fun Y hy n => ?_) X hx
  suffices Y^(m*n) ∈ wordClosure w from this p hp
  cases n with
  | zero => simpa
  | succ n =>
    rw [Nat.mul_comm,pow_mul]
    exact hw _ (pow_pos (fun _ hx _ hy => cone_mul hd hx hy) (hc hy) n)

omit [Fintype A] [DecidableEq A] in
theorem nonzero_piece (h : X ∈ zClosure entries S) (hx : X ≠ 0) : ∃ Y ∈ S, Y ≠ 0 := by
  by_contra! he
  apply hx
  ext i j
  have hh := h (MvPolynomial.X (i,j)) (fun Y hy => by rw [he Y hy,eval_X]; rfl)
  rw [eval_X] at hh
  exact hh

theorem words (hd : ∀ X ∈ D, ∀ Y ∈ D, X*Y ∈ D)
    (hi : ∀ X ∈ D, IsUnit X) (hne : D.Nonempty) (hm : 0 < m) (hu : Uniform D m) :
    ∃ w : Word A, Letters D w ∧
      ∀ X ∈ cone D, ∃ Y ∈ D, X ∈ wordClosure ((Y,false)::w) := by
  obtain ⟨w,hw,ho,hp⟩ := unit_word hd hm hu
  refine ⟨w,hw,fun X hx => ?_⟩
  by_cases hn : X = 0
  · obtain ⟨Y,hy⟩ := hne
    refine ⟨Y,hy,?_⟩
    have hh := cone_scale (S := products ((Y,false)::w)) (add_prefix false 0 Y ho) 0
    rw [zero_smul] at hh
    exact hn.symm ▸ hh
  obtain ⟨S,hs,hx',hs'⟩ := prime_piece hx
  obtain ⟨Z,hz,hn'⟩ := nonzero_piece hx' hn
  obtain ⟨c,Y,hy,he⟩ := hs hz
  have hc : c ≠ 0 := fun h => hn' (by rw [he,h,zero_smul])
  obtain ⟨u,hu⟩ := hi Y hy
  subst Y
  let R := c⁻¹ • (↑u⁻¹ : Sq A)
  have hr : R ∈ cone D := cone_scale (cone_inverse hd u hy) _
  have h₀ : R * Z = 1 := by
    rw [he]
    simp [R,smul_smul,hc]
  have h₁ (M : Sq A) : c • ((u : Sq A) * (R * M)) = M := by
    unfold R
    rw [Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul,
      smul_inv_smul₀ hc]
  have ht := hs'.image (F := (R * ·)) (poly_left R)
  have ht' : (R * ·) '' S ⊆ cone D := by
    rintro _ ⟨M,hM,rfl⟩
    exact cone_mul hd hr (mem_zClosure (hs hM))
  have hg := prime_word hd hm hp ho ht ⟨Z,hz,h₀⟩ ht'
  refine ⟨_,hy,fun p he => hx' p ?_⟩
  intro M hM
  have hM' := hg (Set.mem_image_of_mem _ hM)
  have hh : c • ((u : Sq A) * (R * M)) ∈ wordClosure (((u : Sq A),false)::w) :=
    cone_scale (S := products (((u : Sq A),false)::w)) (add_prefix false 0 _ hM') _
  rw [h₁] at hh
  exact hh p he

end Holant.Words

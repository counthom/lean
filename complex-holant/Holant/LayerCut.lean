import Holant.Layer

/-!
# Nondegeneracy on a matched image

A physical tester is compressed by the same converters. This lets
the image algebra use separation on the original ambient list. No
orthogonality of the projection or its coordinate maps is assumed.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Δ : Menu} {A B I : Type} {a : Bundle A} {b : Bundle B}
  [Fintype A] [Fintype B] {k : Subfield ℂ}
  {H : Submodule ℂ (Sq A)} {P : Sq A} {J : Matrix A B ℂ} {L : Matrix B A ℂ}

def rect (L : Matrix B A ℂ) (J : Matrix A B ℂ) : Sq A →ₗ[ℂ] Sq B where
  toFun X := L * X * J
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' z X := by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

omit [Fintype B] in
theorem rect_apply (X : Sq A) : rect L J X = L*X*J := rfl

theorem Supported.back (h : Supported (J*L) H) {X : Sq A} (hx : X ∈ H) :
    rect J L (rect L J X) = X := by
  rw [rect_apply,rect_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,h.left _ hx,Matrix.mul_assoc,
    h.right _ hx]

theorem Supported.pairing (h : Supported (J*L) H) {X : Sq A} (hx : X ∈ H) (T : Sq A) :
    (rect L J T * rect L J X).trace = (T*X).trace := by
  rw [rect_apply,rect_apply,Matrix.mul_assoc L T J,← Matrix.mul_assoc L,Matrix.mul_assoc,
    ← Matrix.mul_assoc J,← Matrix.mul_assoc J,h.left _ hx,trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J L,← Matrix.mul_assoc X (J*L),h.right _ hx,trace_mul_comm]

variable [DecidableEq B]

theorem Supported.compressed (h : Supported (J*L) H) (m : Multiplicative H)
    (e : L*J = 1) : ∃ S : Subalgebra ℂ (Sq B), S.toSubmodule = H.map (rect L J) := by
  let K := H.map (rect L J)
  have he : (1 : Sq B) ∈ K := by
    refine ⟨_,h.mem,?_⟩
    rw [rect_apply,← Matrix.mul_assoc,e,Matrix.one_mul,e]
  have hm : ∀ X Y, X ∈ K → Y ∈ K → X*Y ∈ K := by
    rintro _ _ ⟨X,hx,rfl⟩ ⟨Y,hy,rfl⟩
    refine ⟨_,m X hx Y hy,?_⟩
    rw [rect_apply,rect_apply,rect_apply,Matrix.mul_assoc (L*X),← Matrix.mul_assoc J,
      ← Matrix.mul_assoc J,h.left _ hy]
    simp only [Matrix.mul_assoc]
  exact ⟨K.toSubalgebra he hm,rfl⟩

omit [Fintype B] [DecidableEq B] in
theorem Family.coordinates (h : Family k Γ a H) (hl : HasMap k Γ b a L)
    (hj : HasMap k Γ a b J) : Family k Γ b (H.map (rect L J)) := by
  obtain ⟨I,f,i,F,hi,hf,rfl⟩ := h
  refine ⟨I,f,i,_,hi,hf.coordinates hl hj,?_⟩
  rw [Submodule.map_span,← Set.range_comp]
  rfl

theorem Layer.sound_image [IsAlgClosed k] [ConjField k] (h : Layer k Γ a (J*L) H)
    (m : Multiplicative H) (hg : Γ.over k) (hq : NoQ k Γ)
    (ht : ∀ X ∈ H, (∀ T, Has k Γ a T → (T*X).trace = 0) → X = 0)
    (e : L*J = 1) (hl : HasMap k Γ b a L) (hj : HasMap k Γ a b J) : Sound H := by
  obtain ⟨S,hs⟩ := h.toSupported.compressed m e
  obtain ⟨I,f,i,F,hi,hf,w⟩ := h.family.coordinates hl hj
  have he : Separates S {T | Has k Γ b T} := by
    intro X hx hX
    change X ∈ S.toSubmodule at hx
    rw [hs] at hx
    obtain ⟨Y,hy,rfl⟩ := hx
    have hz : Y = 0 := by
      apply ht Y hy
      intro T hT
      rw [← h.toSupported.pairing hy]
      exact hX _ ((hl.mul hT).mul hj)
    rw [hz,map_zero]
  have hu := hf.faithful hg hi hq (S := S) (w.trans hs.symm) he
  intro X hx hX
  have hz : rect L J X = 0 := by
    apply hu
    · change rect L J X ∈ S.toSubmodule
      rw [hs]
      exact Submodule.mem_map_of_mem hx
    intro Z hZ
    change Z ∈ S.toSubmodule at hZ
    rw [hs] at hZ
    obtain ⟨Y,hy,rfl⟩ := hZ
    rw [h.toSupported.pairing hy,hX Y hy]
  rw [← h.toSupported.back hx,hz,map_zero]

omit [Fintype B] [DecidableEq B] in
theorem Layer.sound [DecidableEq A] [IsAlgClosed k] [ConjField k]
    (h : Layer k Γ a P H) (m : Multiplicative H) (hg : Γ.over k)
    (hq : NoQ k Γ) (hp : Has k Γ a P)
    (ht : ∀ X ∈ H, (∀ T, Has k Γ a T → (T*X).trace = 0) → X = 0) : Sound H := by
  by_cases hn : P = 0
  · intro X hx _
    rw [← h.left X hx,hn,Matrix.zero_mul]
  obtain ⟨B,f,d,_,J,L,Δ,b,ep,e,t,hj,hl⟩ := supported_image hg hp h.toSupported.idem hn
  subst P
  exact (h.keep t).sound_image m t.over (hq.later t.reach)
    (fun X hx g => ht X hx (fun T hT => g T (HasMap.keep hT t))) e hl hj

omit [Fintype B] [DecidableEq B] in
theorem Layer.balanced_sound [DecidableEq A] [IsAlgClosed k] [ConjField k]
    (h : Layer k Δ a P H) (m : Multiplicative H) (e : Extends k Γ Δ)
    (hq : NoQ k Δ) (hp : Has k Δ a P) (hb : BalancedList Γ) (hs : H ≤ operators k Γ a) :
    Sound H :=
  h.sound m e.over hq hp fun _ hx g => hb.separate (hs hx) fun T ht => g T (HasMap.keep ht e)

end Holant.Tower

import Holant.LocalTower

/-!
# Projecting the result of a wiring onto one sector

Only one joint family is used. It suffices that its span contain the
individual sector identities. Keeping the two outside tests on the
same label gives a marked family even for an arbitrary intervening
operation. The labels of its arguments can be independent.
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A B C I : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C}
  {k : Subfield ℂ} {H K : Submodule ℂ (Sq A)} {L : Submodule ℂ (Sq B)}
  {P : I → Sq A}

structure Available (k : Subfield ℂ) (Ω Γ : Menu) (a : Bundle A)
    (H : Submodule ℂ (Sq A)) : Prop where
  family : Family k Γ a H
  visible : H ≤ operators k Ω a

theorem TopLayer.available [Fintype I] [Fintype A] (h : TopLayer k Ω Γ a P H) :
    Available k Ω Γ a H := ⟨h.family,h.visible⟩

theorem Available.map (h : Available k Ω Γ a H) (f : Sq A →ₗ[ℂ] Sq B)
    (d : ∀ {I : Type} [Fintype I] {i : Bundle I} {M : I → Sq A}, Alphabet k Γ i →
      Exposed k Γ i a M → Exposed k Γ i b (fun t => f (M t)))
    (e : ∀ X ∈ operators k Ω a, f X ∈ operators k Ω b) :
    Available k Ω Γ b (H.map f) := by
  obtain ⟨⟨I,_,i,M,hi,m,rfl⟩,v⟩ := h
  refine ⟨⟨I,inferInstance,i,_,hi,d hi m,?_⟩,?_⟩
  · rw [Submodule.map_span,← Set.range_comp]
    rfl
  rintro _ ⟨X,hx,rfl⟩
  exact e X (v hx)

theorem span_bilinear {I J : Type} {M : I → Sq A} {N : J → Sq B}
    (f : Sq A →ₗ[ℂ] Sq B →ₗ[ℂ] Sq C)
    (X) (hx : X ∈ Submodule.span ℂ (Set.range M))
    (Y) (hy : Y ∈ Submodule.span ℂ (Set.range N)) :
    f X Y ∈ Submodule.span ℂ (Set.range fun z : I × J => f (M z.1) (N z.2)) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add v w _ _ e g => rw [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ e g
  | smul z v _ e => rw [map_smul,LinearMap.smul_apply]; exact Submodule.smul_mem _ _ e
  | mem _ he =>
    obtain ⟨i,rfl⟩ := he
    induction hy using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add v w _ _ e g => rw [map_add]; exact Submodule.add_mem _ e g
    | smul z v _ e => rw [map_smul]; exact Submodule.smul_mem _ _ e
    | mem _ he =>
      obtain ⟨j,rfl⟩ := he
      exact Submodule.subset_span (Set.mem_range_self (i,j))

theorem Available.two (h : Available k Ω Γ a H) (g : Available k Ω Γ b L)
    (f : Sq A →ₗ[ℂ] Sq B →ₗ[ℂ] Sq C)
    (d : ∀ {I J : Type} [Fintype I] [Fintype J] {i : Bundle I} {j : Bundle J}
      {M : I → Sq A} {N : J → Sq B}, Alphabet k Γ i → Alphabet k Γ j →
      Exposed k Γ i a M → Exposed k Γ j b N →
      Exposed k Γ (i ⊙ₕ j) c (fun z => f (M z.1) (N z.2)))
    (e : ∀ X ∈ operators k Ω a, ∀ Y ∈ operators k Ω b, f X Y ∈ operators k Ω c) :
    ∃ U, Available k Ω Γ c U ∧ ∀ X ∈ H, ∀ Y ∈ L, f X Y ∈ U := by
  obtain ⟨⟨I,_,i,M,hi,m,rfl⟩,v⟩ := h
  obtain ⟨⟨J,_,j,N,hj,n,rfl⟩,w⟩ := g
  refine ⟨_,⟨⟨I × J,inferInstance,i ⊙ₕ j,_,hi.pair hj,d hi hj m n,rfl⟩,?_⟩,span_bilinear f⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact e _ (v (Submodule.subset_span (Set.mem_range_self x))) _
    (w (Submodule.subset_span (Set.mem_range_self y)))

variable [Fintype I] [Fintype A]

theorem TopLayer.crop (h : TopLayer k Ω Γ a P H) (s : Separated P)
    (p : Shown k Γ a P) (hg : Γ.over k)
    (g : Available k Ω Γ a K) (hp : ∀ i, P i ∈ K) (i) (X) (hx : X ∈ K) :
    P i * X * P i ∈ H := by
  obtain ⟨⟨J,_,j,M,hj,m,rfl⟩,v⟩ := g
  obtain ⟨l,hl,f⟩ := p
  let F (z : I × J) := P z.1 * M z.2 * P z.1
  let W := Submodule.span ℂ (Set.range F)
  have he (t : I) (Y) (hy : Y ∈ Submodule.span ℂ (Set.range M)) : P t * Y * P t ∈ W := by
    induction hy using Submodule.span_induction with
    | mem _ u =>
      obtain ⟨r,rfl⟩ := u
      exact Submodule.subset_span (Set.mem_range_self (t,r))
    | zero => simp
    | add _ _ _ _ e d => rw [Matrix.mul_add,Matrix.add_mul]; exact W.add_mem e d
    | smul z _ _ e => rw [Matrix.mul_smul,Matrix.smul_mul]; exact W.smul_mem z e
  have hw (t : I) : P t ∈ W := by
    simpa [s t t] using he t (P t) (hp t)
  have hs : Supported (∑ t, P t) W := by
    refine .of_span (W.sum_mem fun t _ => hw t) ?_ ?_
    · intro z
      dsimp only [F]; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s.sum_left]
    intro z
    dsimp only [F]; rw [Matrix.mul_assoc,s.sum_right]
  have hc : ∀ t Y, Y ∈ W → P t * Y = Y * P t := by
    intro t Y hy
    induction hy using Submodule.span_induction with
    | mem _ m' =>
      obtain ⟨⟨r,q⟩,rfl⟩ := m'
      dsimp only [F]
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (P r * M q) (P r) (P t)]
      by_cases e : t = r
      · subst r; simp [s t t]
      simp [s t r,s r t,e,Ne.symm e]
    | zero => simp
    | add _ _ _ _ e d => rw [Matrix.mul_add,Matrix.add_mul,e,d]
    | smul z _ _ e => rw [Matrix.mul_smul,Matrix.smul_mul,e]
  have hm := f.lift_left (hj.copies hg)
  have hf : Exposed k Γ (l ⊙ₕ j) a F :=
    (f.product m).mul hm ((hl.pair hj).copies hg)
  apply h.greatest W ⟨⟨hs,I × J,inferInstance,_,_,hl.pair hj,hf,rfl⟩,hw,hc⟩ _ (he i X hx)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨t,r⟩,rfl⟩
  have pt := h.visible (h.has t)
  exact op_mul (op_mul pt (v (Submodule.subset_span (Set.mem_range_self r)))) pt

end Holant.Tower

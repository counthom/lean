import Holant.LayerBlocks

/-!
# Closure under tensoring, reordering, partial trace and joining

A family need not be maximal to supply an input to a contraction.
Only the output space has to be maximal.
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A B C I : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C}
  {k : Subfield ℂ} {H : Submodule ℂ (Sq A)} {L : Submodule ℂ (Sq B)}
  {V : Submodule ℂ (Sq (A × B))} {W : Submodule ℂ (Sq (B × C))}
  {U : Submodule ℂ (Sq (A × C))} {P : I → Sq A} {Q : I → Sq B} {R : I → Sq C}
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]

structure BlockFamily (k : Subfield ℂ) (Ω Γ : Menu) (a : Bundle A)
    (P : I → Sq A) (H : Submodule ℂ (Sq A)) : Prop extends Available k Ω Γ a H where
  has : ∀ i, P i ∈ H
  blocks : ∀ X ∈ H, InBlocks P P X

theorem Room.familyIn (h : Room k Ω Γ a P H) : BlockFamily k Ω Γ a P H :=
  ⟨h.available,h.has,fun _ => h.blocks'⟩

theorem Room.includes (h : Room k Ω Γ a P H) {K} (g : BlockFamily k Ω Γ a P K) : K ≤ H :=
  fun _ hx => h.accept g.toAvailable g.has hx (g.blocks _ hx)

theorem reindex_prod (e : A ≃ B) (X Y : Sq B) :
    reindex e (X * Y) = reindex e X * reindex e Y :=
  (submatrix_mul_equiv X Y e e e).symm

theorem BlockFamily.reorder (h : BlockFamily k Ω Γ b Q L)
    {e : A ≃ B} (p : Bundle.Perm a b e) (u : ∀ i, reindex e (Q i) = P i) :
    BlockFamily k Ω Γ a P (L.map (reindex e)) := by
  refine ⟨h.toAvailable.perm p,fun i => ⟨_,h.has i,u i⟩,?_⟩
  rintro _ ⟨X,hx,rfl⟩
  have he := congrArg (reindex e) (show ∑ i, Q i * X * Q i = X from h.blocks X hx)
  simp_rw [map_sum,reindex_prod,u] at he
  exact he

theorem BlockFamily.flip (h : BlockFamily k Ω Γ (a ⊙ₕ b) (both P Q) V) :
    BlockFamily k Ω Γ (b ⊙ₕ a) (both Q P) (V.map (reindex (Equiv.prodComm _ _))) := by
  apply h.reorder (.comm _ _)
  intro t
  ext ⟨i,j⟩ ⟨r,s⟩
  exact mul_comm _ _

theorem Room.tensor (h : Room k Ω Γ (a ⊙ₕ b) (both P Q) V)
    (f : BlockFamily k Ω Γ a P H) (g : BlockFamily k Ω Γ b Q L)
    (i : I) {X} (hx : X ∈ H) {Y} (hy : Y ∈ L) :
    (P i * X * P i) ⊗ₖ (Q i * Y * Q i) ∈ V := by
  obtain ⟨U,u,p⟩ := f.toAvailable.kron g.toAvailable
  rw [mul_kronecker_mul,mul_kronecker_mul]
  exact h.crop h.sep h.shown h.over u (fun i => p _ (f.has i) _ (g.has i))
    i _ (p X hx Y hy)

omit [Fintype I] [Fintype A] in
theorem spread_one [DecidableEq B] (X : Sq (A × B)) :
    act (spread X) 1 = partialTrace X := by
  ext i j
  change (spread X *ᵥ flat 1) (i,j) = Interaction.left X i j
  simp [spread,mulVec,dotProduct,flat,one_apply,Fintype.sum_prod_type,Interaction.left]

theorem InBlocks.apply {T : Matrix (A × A) (B × B) ℂ}
    (h : InBlocks (through P) (through Q) T)
    (p : Separated P) (X : Sq B) : InBlocks P P (act T X) := by
  have he := congrArg (fun M => act M X) (h.left p.through)
  rw [act_mul,sum_act] at he
  simp_rw [through,act_kron,transpose_transpose] at he
  exact he

theorem BlockFamily.trace [DecidableEq B] (h : BlockFamily k Ω Γ (a ⊙ₕ b) (both P Q) V)
    (p : Separated P) (q : ∀ i, (Q i).trace ≠ 0) :
    BlockFamily k Ω Γ a P (V.map partialTrace) := by
  refine ⟨h.toAvailable.trace,fun i => ?_,?_⟩
  · have he : partialTrace (both P Q i) = (Q i).trace • P i :=
      Interaction.left_kron (P i) (Q i)
    refine ⟨_,V.smul_mem (Q i).trace⁻¹ (h.has i),?_⟩
    rw [map_smul,he,inv_smul_smul₀ (q i)]
  rintro _ ⟨X,hx,rfl⟩
  rw [← spread_one]
  exact ((InBlocks.spread_iff X).mp (h.blocks X hx)).apply p 1

theorem Room.splice (h : Room k Ω Γ (a ⊙ₕ c) (both P R) U)
    (f : BlockFamily k Ω Γ (a ⊙ₕ b) (both P Q) V)
    (g : BlockFamily k Ω Γ (b ⊙ₕ c) (both Q R) W)
    (p : Separated P) (q : Separated Q) (t : ∀ i, (Q i).trace ≠ 0)
    {X} (hx : X ∈ V) {Y} (hy : Y ∈ W) :
    Tower.splice X Y ∈ U := by
  obtain ⟨D,d,w⟩ := f.toAvailable.link g.toAvailable
  refine h.accept d (fun i => ?_) (w X hx Y hy) ?_
  · have he := w _ (f.has i) _ (g.has i)
    rw [both,both,splice_kron,q.idem] at he
    simpa only [inv_smul_smul₀ (t i),both] using D.smul_mem (Q i).trace⁻¹ he
  rw [InBlocks.spread_iff,spread_splice]
  exact ((InBlocks.spread_iff X).mp (f.blocks _ hx)).mul
    ((InBlocks.spread_iff Y).mp (g.blocks _ hy)) p.through q.through

end Holant.Tower

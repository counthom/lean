import Holant.MeasurementSectorTerms

/-!
# The oriented sum on matched sectors

On a coherent first tuple the physical sum over all second tuples is
exactly the character sum for that sector. Any incoherent first tuple
gives zero. The nonzero values are thus the required full family of
one-dimensional measurements on the matched sector power.
-/

namespace Holant.Measurement.Corners
open Matrix
noncomputable section

variable {W B J A : Type} {D G : B → Type}
  [Fintype W] [Fintype J] [DecidableEq J] [Nonempty J] [Fintype A] [DecidableEq A]
  [∀ b, DecidableEq (D b)] [∀ b, Fintype (D b)] [∀ b, Nonempty (D b)]
  [∀ b, CommGroup (G b)] [∀ b, Fintype (G b)] [Fintype B] (S : Corners W D)
  (P : ∀ b, RaySystem (G b) (D b)) (e : A ≃ (J → W)) (v : J → J ⊕ J → ℤ)

def aligned (x : Σ b, J → G b) : Sq (A × A) :=
  (S.replicas (doubles e)).into x.1 ((P x.1).measurement v x.2)

def wordSum (s : J → Σ b, G b) : Sq (A × A) := ∑ t, S.term P e v s t

theorem word_same (b : B) (s : J → G b) :
    S.wordSum P e v (sameSector b s) = S.aligned P e v ⟨b, s⟩ := by
  symm
  rw [wordSum, aligned, RaySystem.measurement, Finset.smul_sum, into_sum]
  apply Fintype.sum_of_injective _ (sameSector_injective b)
  · intro t ht
    by_contra hn
    obtain ⟨c, x, y, he, hy⟩ := S.uniform_of_nonzero P e v _ _ hn
    obtain ⟨j⟩ := ‹Nonempty J›
    have hc : c = b := (Sigma.mk.inj (congrFun he j)).1
    subst c
    exact ht ⟨y, hy⟩
  · intro t
    exact (S.term_same P e v b s t).symm

theorem word_presents : Presents (S.wordSum P e v) (S.aligned P e v) := by
  constructor
  · intro s
    by_cases hz : S.wordSum P e v s = 0
    · exact Or.inl hz
    · have ht : ∃ t, S.term P e v s t ≠ 0 := by
        by_contra! h
        exact hz (Finset.sum_eq_zero fun t _ => h t)
      obtain ⟨t, ht⟩ := ht
      obtain ⟨b, x, _, he, _⟩ := S.uniform_of_nonzero P e v s t ht
      subst s
      exact Or.inr ⟨⟨b,x⟩, S.word_same P e v b x⟩
  · rintro ⟨b, x⟩
    exact ⟨sameSector b x, S.word_same P e v b x⟩

variable {v} {N : ℕ}

omit [DecidableEq A] in
theorem aligned_resolution (hn : ∀ b, Fintype.card (G b) ∣ N) (hv : IntegerRows (2 * N) v) :
    PartialResolution (S.aligned P e v) :=
  (S.replicas (doubles e)).resolution (G := fun b => J → G b)
    (P := fun b => (P b).measurement v) (fun b => (P b).measurement_resolution (hn b) hv)

omit [DecidableEq A] in
theorem aligned_total (hn : ∀ b, Fintype.card (G b) ∣ N) (hv : IntegerRows (2 * N) v) :
    ∑ x, S.aligned P e v x = ∑ b, (S.replicas (doubles e)).into b 1 :=
  (S.replicas (doubles e)).total (G := fun b => J → G b)
    (P := fun b => (P b).measurement v) (fun b => (P b).measurement_resolution (hn b) hv)

omit [DecidableEq A] [∀ b, Nonempty (D b)] [Fintype B] in
theorem aligned_commute {q : ℕ} (hv : IntegerRows q v) (x : Σ b, J → G b) (g : G x.1) :
    Commute (S.aligned P e v x)
      ((S.replicas (doubles e)).into x.1 (tensor (fun _ : J ⊕ J => ((P x.1).U g).val))) := by
  rw [commute_iff_eq, aligned, into_mul, into_mul, ((P x.1).measurement_commute hv x.2 g).eq]

end
end Holant.Measurement.Corners

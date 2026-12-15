import Holant.TwistPhysical

/-!
# Physical equal-copy and opposite-strand tensors

The coefficients work for any open input on each of the copies.
Matching labels gives exactly the two contractions of the program.
-/

open Matrix
noncomputable section
namespace Holant.Measurement.Device
open Classical Tower Closing Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {E I : Type} [Fintype E] [DecidableEq E] {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (z : ∀ j, (g j).B) (t : E → I)
    {σ : Equiv.Perm E} (ht : ∀ i, t (σ i) = t i) {s : Finset E}

theorem simultaneous (hs : Starts σ s) (l : Boundary (words g z t)) :
    ∃ c : (J ⊕ J → Boundary (rays g z t)) → ℂ, ∀ T : J ⊕ J → Open (ambient q t),
      parallelRaw g z t T l =
        ∑ x, c x * ∏ j, independentRaw g z t ht (T j) (x j)
          (fun i => x (Shift.byEdge (J ⊕ J) s i j) i) := by
  obtain ⟨c,e⟩ := shift_expansion g z t ht hs l
  exact ⟨c,fun T => by simp_rw [parallel_restrict,independent_restrict]; exact e _⟩

theorem parallel_same (T : Open (ambient q t)) (l : Boundary (words g z t)) :
    parallelRaw g z t (fun _ => T) l =
      firstValue (p := portAt q t) (deviceAt g t) (sectorAt g z t) T l l := by
  rw [parallel_restrict,first_eq,supportTerm]
  exact (matching _ (fun i => (g (t i)).resolve (z (t i))) l).symm

omit [Fintype E] [DecidableEq E] in
theorem crossing_same (i : E) (x : rays g z t i) :
    crossing g z t i x x =
      secondGates (p := portAt q t) (deviceAt g t) (sectorAt g z t) i x :=
  ((g (t i)).S.mixed_eq (g (t i)).P ⟨z (t i),x⟩).symm

theorem independent_same (T : Open (ambient q t)) (x : Boundary (rays g z t)) :
    independentRaw g z t ht T x x =
      matched (p := portAt q t) (deviceAt g t) (sectorAt g z t) T σ
        (sizes σ (physical q) t ht) x x := by
  rw [independentRaw,matched,term]
  apply congrArg (close _)
  funext i
  rw [crossing_same]
  exact ((g (t i)).S.mixed_partial (g (t i)).P |>.idempotent ⟨z (t i),x i⟩).eq.symm

end Holant.Measurement.Device

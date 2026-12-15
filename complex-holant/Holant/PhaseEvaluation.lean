import Holant.PhaseDummy

/-! # The two measurements on an arbitrary family of measured edges -/

open Matrix
noncomputable section
namespace Holant.Measurement
open Classical Tower
variable {Γ Δ : Menu} {k : Subfield ℂ} {W J : Type} [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Nonempty J] {w : Bundle W} {v : J → J ⊕ J → ℤ}

namespace Device
open Closing Residual.Scaling.Words
variable {E : Type} [Fintype E] [DecidableEq E] {p : E → Port}
  (d : ∀ i, Device k Γ (p i).wire v) (b : ∀ i, (d i).B)

abbrev SectorAt (i : E) := (d i).D (b i)
abbrev RayAt (i : E) := (d i).G (b i)
abbrev wordLines := fun i => J → RayAt d b i

def equalLines : Lines (CopiesOf (SectorAt d b) (J ⊕ J)) (wordLines d b) :=
  fun i => ((d i).P (b i)).measurement v

def oppositeLines : Lines (Doubled (SectorAt d b)) (RayAt d b) :=
  fun i => ((d i).P (b i)).mixedGate

variable (T : Open (SectorAt d b)) (σ : Equiv.Perm E)
    (same : ∀ i, count (SectorAt d b) (σ i) = count (SectorAt d b) i)

/-- The powers have exactly the same external labels, encoded in T. -/
def supportTerm := term (copies T (J ⊕ J)) (equalLines d b)

def valueTerm := term (auxiliary T (dummy (SectorAt d b) σ same)) (oppositeLines d b)

theorem power : (∑ x, supportTerm d b T x x) = T.trace ^ Fintype.card (J ⊕ J) :=
  equal_copy T (fun i => (d i).resolve (b i))

theorem same_support : (∑ x, supportTerm d b T x x) ≠ 0 ↔ T.trace ≠ 0 :=
  support T (fun i => (d i).resolve (b i))

theorem on_support (ht : T.trace ≠ 0) : ∃ x, supportTerm d b T x x ≠ 0 :=
  witness T (fun i => (d i).resolve (b i)) ht

theorem single_copy {s : Finset E} (hs : Starts σ s) :
    (∑ x, valueTerm d b T σ same x x) = T.trace * dimensions (SectorAt d b) s :=
  (opposite T _ (fun i => (d i).reverse (b i))).trans
    (congrArg (T.trace * ·) (dummy_trace _ _ same hs))

theorem recover {s : Finset E} (hs : Starts σ s) :
    T.trace = (∑ x, valueTerm d b T σ same x x) / dimensions (SectorAt d b) s := by
  rw [single_copy d b T σ same hs,mul_div_cancel_right₀ _ (dimensions_ne _ _)]

/-- Neither branch takes a root of a complex number. -/
theorem branches {s : Finset E} (hs : Starts σ s) :
    ((∑ x, supportTerm d b T x x) = 0 ∧ T.trace = 0) ∨
    ((∑ x, supportTerm d b T x x) ≠ 0 ∧ (∃ x, supportTerm d b T x x ≠ 0) ∧
      dimensions (SectorAt d b) s ≠ 0 ∧
      T.trace = (∑ x, valueTerm d b T σ same x x) / dimensions (SectorAt d b) s) := by
  by_cases e : T.trace = 0
  · exact Or.inl ⟨not_ne_iff.mp (fun h => (same_support d b T).mp h e),e⟩
  exact Or.inr ⟨(same_support d b T).mpr e,on_support d b T e,dimensions_ne _ _,
    recover d b T σ same hs⟩

end Device
end Holant.Measurement

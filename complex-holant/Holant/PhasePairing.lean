import Holant.PhaseTyped

/-! # The single-copy evaluation uses only physical dummy matchings -/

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

variable (T : Open (physical p)) (σ : Equiv.Perm E)
    (wide : ∀ i, count (physical p) (σ i) = count (physical p) i)
    (same : ∀ i, count (SectorAt d b) (σ i) = count (SectorAt d b) i)

def matched := term (auxiliary T (dummy (physical p) σ wide)) (secondGates d b)

theorem matched_eq (h : Preserves σ wide same (fun i => (d i).S.read (b i))) (x y) :
    matched d b T σ wide x y = valueTerm d b (restricted d b T) σ same x y := by
  have hg : secondGates d b =
      fun i j => (opposed d i).into (b i) (oppositeLines d b i j) :=
    funext fun i => funext fun j => (d i).S.mixed_eq (d i).P ⟨b i,j⟩
  rw [matched,hg,physical_term]
  exact congrArg (fun U => term U (oppositeLines d b) x y)
    (physical_dummy (spaces d) b σ wide same h T)

theorem matched_trace (h : Preserves σ wide same (fun i => (d i).S.read (b i)))
    {s : Finset E} (hs : Starts σ s) :
    (restricted d b T).trace =
      (∑ x, matched d b T σ wide x x) / dimensions (SectorAt d b) s := by
  simp_rw [matched_eq d b T σ wide same h]
  exact recover _ _ _ σ same hs

section Indexed
variable {I : Type} {q : I → Port} (g : ∀ j, Device k Γ (q j).wire v)
  (z : ∀ j, (g j).B) (t : E → I) (ht : ∀ i, t (σ i) = t i)

theorem ordinary (T : Open (fun i => (q (t i)).ι)) {s : Finset E} (hs : Starts σ s) :
    (restricted (p := fun i => q (t i)) (fun i => g (t i)) (fun i => z (t i)) T).trace =
      (∑ x, matched (p := fun i => q (t i)) (fun i => g (t i)) (fun i => z (t i)) T σ
        (sizes σ (physical q) t ht) x x) /
      dimensions (fun i => SectorAt g z (t i)) s :=
  matched_trace _ _ _ σ _ _ (typed σ (physical q) (SectorAt g z) t ht
    (fun j => (g j).S.read (z j))) hs

end Indexed
end Device
end Holant.Measurement

import Holant.PhaseAuxiliary

/-!
# Using the physical measurements on all edges

Here the entries inserted at the two ends are exactly the named
ambient gates, including the sector indices. There is no assumption
that their rank-one factors can be used as unary signatures.
-/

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

abbrev physical (p : E → Port) := fun i => (p i).ι
abbrev spaces := fun i => (d i).S
abbrev sections := fun i => doubles (d i).e
abbrev together := fun i => ((d i).S.replicas (doubles (d i).e))
abbrev opposed := fun i => (d i).S.matrixSpace

def firstGates := fun i (x : wordLines d b i) =>
  (d i).S.aligned (d i).P (d i).e v ⟨b i,x⟩

def secondGates := fun i (x : RayAt d b i) => (d i).S.mixed (d i).P ⟨b i,x⟩

variable (T : Open (physical p)) (σ : Equiv.Perm E)
    (same : ∀ i, count (SectorAt d b) (σ i) = count (SectorAt d b) i)

def restricted := restrict (spaces d) b T

def firstValue := term (sheets (sections d) T) (firstGates d b)
def secondValue := term (auxiliary T (extendAux (spaces d) b (dummy _ σ same))) (secondGates d b)

theorem sum_restricted : ∑ b, (restricted d b T).trace = T.trace :=
  sector_sum (spaces d) (fun i => (d i).total) T

theorem first_eq (x y) :
    firstValue d b T x y = supportTerm d b (restricted d b T) x y := by
  have he := physical_term (together d) b (sheets (sections d) T) (equalLines d b) x y
  rw [show restrict (together d) b (sheets (sections d) T) =
    copies (restricted d b T) (J ⊕ J) from restrict_copies (spaces d) b (sections d) T] at he
  exact he

theorem second_eq (x y) :
    secondValue d b T σ same x y = valueTerm d b (restricted d b T) σ same x y := by
  have hg : secondGates d b =
      fun i j => (opposed d i).into (b i) (oppositeLines d b i j) :=
    funext fun i => funext fun j => (d i).S.mixed_eq (d i).P ⟨b i,j⟩
  rw [secondValue,hg,physical_term]
  exact congrArg (fun U => term U (oppositeLines d b) x y)
    (auxiliary_on_sector (spaces d) b T (dummy _ σ same))

theorem first_power :
    (∑ x, firstValue d b T x x) = (restricted d b T).trace ^ Fintype.card (J ⊕ J) := by
  simp_rw [first_eq]
  exact power _ _ _

theorem second_single {s : Finset E} (hs : Starts σ s) :
    (restricted d b T).trace =
      (∑ x, secondValue d b T σ same x x) / dimensions (SectorAt d b) s := by
  simp_rw [second_eq]
  exact recover _ _ _ σ same hs

theorem choice {s : Finset E} (hs : Starts σ s) :
    ((∑ x, firstValue d b T x x) = 0 ∧ (restricted d b T).trace = 0) ∨
    ((∑ x, firstValue d b T x x) ≠ 0 ∧ (∃ x, firstValue d b T x x ≠ 0) ∧
      dimensions (SectorAt d b) s ≠ 0 ∧
      (restricted d b T).trace =
        (∑ x, secondValue d b T σ same x x) / dimensions (SectorAt d b) s) := by
  simp_rw [first_eq,second_eq]
  exact branches _ _ _ σ same hs

end Device
end Holant.Measurement

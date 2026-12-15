import Holant.MeasurementBendTrace
import Holant.MeasurementSecond

/-!
# Physical partial trace on two positions

Restrict the two inputs to the same sector. Bending the partial exchange
acts on each position by unnormalized trace of the first factor. One
further exchange gives the matrix-space display with spectator identity.
-/

namespace Holant.Measurement.Corners
open Matrix
noncomputable section

variable {W B I : Type} {A D T : B → Type}
  [Fintype W] [∀ b, Fintype (A b)] [∀ b, DecidableEq (A b)]

section
variable (S : Corners W A)

def pull (b : B) : Sq W →ₗ[ℂ] Sq (A b) where
  toFun X := S.read b * X * S.put b
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' z X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem into_pull (b : B) (X : Sq W) :
    S.into b (S.pull b X) = S.into b 1 * X * S.into b 1 := by
  change S.put b * (S.read b * X * S.put b) * S.read b = _
  simp only [into, Matrix.mul_one, Matrix.mul_assoc]

theorem uncouple_into (b : B) (X : Sq (A b × A b)) :
    uncouple (S.pairSpace.into b X) = S.matrixSpace.into b (uncouple X) := by
  apply realigned_injective
  rw [realigned_uncouple, S.realigned_into, realigned_uncouple]

end

variable [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)] [∀ b, Nonempty (D b)]
  [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)]
  (S : Corners W (fun b => D b × T b))

theorem traced_pair (b : B) (X : Sq ((D b × T b) × (D b × T b))) :
    realigned (bend (S.partialSwap b) * uncouple (S.pairSpace.into b X) * bend (S.partialSwap b)) =
      (S.secondPair b).repr (traceFirstPair X) := by
  rw [partialSwap, S.bend_into, S.uncouple_into, into_mul, into_mul, S.realigned_into,
    pair_trace_bend, secondPair_repr]

theorem secondPair_to_code (b : B) (X : Sq (T b × T b)) :
    uncouple (S.partialSwap b * (S.secondPair b).repr X) =
      (S.secondCode b).repr (uncouple X) := by
  rw [partialSwap, secondPair_repr, into_mul, S.uncouple_into, remove_swap, secondCode_repr]

variable [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {w : Bundle W} {r : Bundle B}
  {F : I → Sq (W × W)}

omit [∀ b, Nonempty (D b)] in
theorem display_matched (ht : Exposed k Γ r w (fun b => S.into b 1))
    (hf : Exposed k Γ a (w ⊙ₕ w) F) (hr : Copies k Γ r) (ha : Copies k Γ a) :
    Exposed k Γ (r ⊙ₕ a) (w ⊙ₕ w)
      (fun z => S.pairSpace.into z.1 (S.pairSpace.pull z.1 (F z.2))) := by
  have hh : Exposed k Γ r (w ⊙ₕ w) S.matchPair := ht.tensor ht hr
  have hg := hh.lift_left ha
  simp only [S.pairSpace.into_pull, ← S.matchPair_eq]
  exact ((hh.product hf).mul hg (hr.product ha))

theorem display_traced (ht : Exposed k Γ r w (fun b => S.into b 1))
    (hx : Exposed k Γ r (w ⊙ₕ w) S.partialSwap)
    (hf : Exposed k Γ a (w ⊙ₕ w) F) (hr : Copies k Γ r) (ha : Copies k Γ a) :
    SectorDisplay k Γ r a (w ⊙ₕ w) S.secondPair
      (fun b i => traceFirstPair (S.pairSpace.pull b (F i))) := by
  have hm := S.display_matched ht hf hr ha
  have hb := (hx.lift_left ha).bend
  have hc := hr.product ha
  have he := ((hb.mul hm.uncouple hc).mul hb hc).paired_order
  simp only [S.traced_pair] at he
  exact he

theorem display_matrix_space (ht : Exposed k Γ r w (fun b => S.into b 1))
    (hx : Exposed k Γ r (w ⊙ₕ w) S.partialSwap)
    (hf : Exposed k Γ a (w ⊙ₕ w) F) (hr : Copies k Γ r) (ha : Copies k Γ a) :
    SectorDisplay k Γ r a (ends w) S.secondCode
      (fun b i => uncouple (traceFirstPair (S.pairSpace.pull b (F i)))) := by
  have hm := S.display_traced ht hx hf hr ha
  have he := ((hx.lift_left ha).mul hm (hr.product ha)).uncouple
  simp only [S.secondPair_to_code] at he
  exact he

end
end Holant.Measurement.Corners

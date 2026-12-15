import Holant.ChosenSlice

/-! # The common boundary lifts through both measured graphs -/

open scoped Kronecker
open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement.Closing Measurement.Device
variable {M U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X]
    {A : M → Edge} {S : U → Edge} {P : M → Port} {Q : U → Port}
    {G : X → Ports (M ⊕ U)} {k : Subfield ℂ} {Γ : Menu}
    (D : Ops (physicalTypes S) Q) (b : Sections S)
variable {K Y : Type} [Fintype K] [DecidableEq K] [Fintype Y] {H : M → Port}
    {N : Y → Ports (M ⊕ K × U)}
    {x : State (ports P Q) G}

abbrev spreadSections (K : Type) (b : Sections S) : Sections (copies K S) :=
  fun i => b i.2

omit [DecidableEq K] [DecidableEq U] in
theorem spread_weight (w : K → Ends Q) :
    weight (copiedOps K D) (spreadSections K b) (distribute K Q w) =
      ∏ j, weight D b (w j) := by
  rw [weight,Fintype.prod_prod_type]
  rfl

omit [DecidableEq M] in
theorem copied_selected (e : ∀ i, (H i).ι ≃ (K → (P i).ι))
    {y : State (ports H (layers K Q)) N} (h : copiedEntry e x y) :
    selected (copiedOps K D) (spreadSections K b) y =
      sheets e (selected D b x) := by
  ext u v
  let f (j : K) (w : Ends Q) :=
    weight D b w * slice x w (fun i => e i (u i) j) (fun i => e i (v i) j)
  simp only [selected,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,submatrix_apply,
    Measurement.Closing.sheets,Measurement.tensor,of_apply]
  change _ = ∏ j, ∑ w, f j w
  rw [← (distribute K Q).sum_comp,Fintype.prod_sum f]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [spread_weight,h,← Finset.prod_mul_distrib]

omit [DecidableEq M] in
theorem paired_selected {F : Y → Ports (M ⊕ U)}
    {B : Open (Measurement.Device.physical P)} {y : State (ports (doubled P) Q) F}
    (h : pairedEntry B x y) :
    selected D b y = auxiliary (selected D b x) B := by
  ext u v
  simp only [selected,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,h _,
    auxiliary,submatrix_apply,kroneckerMap_apply,Finset.sum_mul,mul_assoc]

end Holant.Layout.Network.Faces

import Holant.MixedPairing

/-! # Summing the physical assignments using a single name at each edge -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement
variable {Γ : Menu} {k : Subfield ℂ} {E M U X : Type}
    [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U]
    [Fintype X] {H : X → Ports E} {W : E → Port} {R : E → Edge} {A : M → Edge} {S : U → Edge}

theorem section_total (p : LabelsFor k Γ R H) (c : Compression.Closed H)
    (D : Ops (physicalTypes R) W) (x : State W H) :
    ∑ b : Sections R, value (p.expose (push D x)) (label p (sameProfile b)) =
      closedValue (push D x) := by
  simp_rw [through_gates p c]
  rw [Finset.sum_comm,close_ops c]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.mul_sum]
  apply congrArg (raw x w * ·)
  let f (i : E) (s : (R i).sectors.I) :=
    ((D i false)ᵀ * (R i).sectors.P s * D i true) (w (i,false)) (w (i,true))
  refine (Fintype.prod_sum f).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold f
  rw [← Matrix.sum_apply,← Matrix.sum_mul,← Matrix.mul_sum,(R i).sectors.total,Matrix.mul_one]

abbrev asSections (A : M → Edge) (S : U → Edge) :
    Sections A × Sections S ≃ Sections (edges A S) where
  toFun x := union x.1 x.2
  invFun u := (fun i => u (.inl i),fun j => u (.inr j))
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl

variable {G : X → Ports (M ⊕ U)} {P : M ⊕ U → Port}

theorem sections_sum (p : LabelsFor k Γ (edges A S) G) (c : Compression.Closed G)
    (D : Ops (physicalTypes (edges A S)) P) (x : State P G) :
    (∑ a : Sections A, ∑ b : Sections S,
      value (p.expose (push D x)) (label p (mixed (sameProfile a) (sameProfile b)))) =
      closedValue (push D x) := by
  rw [← section_total p c,← (asSections A S).sum_comp,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg (fun r => value _ (label p r)) (profile_union b a).symm

end Holant.Layout.Network.Faces

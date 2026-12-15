import Holant.PeakSeparation

/-!
# The orbit of a list as a single vector

Every table keeps its own bundle of ports. A left translation preserves
the inner product on their direct sum. The scalar coefficient and all
its powers are admissible weights for the diagram averaging lemma.
-/
open Matrix
open scoped InnerProductSpace
noncomputable section
namespace Holant.Replica
open Classical

scoped instance finiteTable (t : Table) : Fintype t.ι := @Fintype.ofFinite _ t.slots.finite

variable {A : Type} [Fintype A] {k : Subfield ℂ} {Γ : Menu}

theorem drive_one (a : Bundle A) (v : A → ℂ) : drive a v 1 = v := by
  rw [drive,rho_one,one_mulVec]

theorem drive_mul (a : Bundle A) (v : A → ℂ) (u g : GroupU) :
    drive a v (u*g) = rho u a *ᵥ (drive a v g) := by
  rw [drive,drive,rho_mul,mulVec_mulVec]

theorem move_across (a : Bundle A) (v w : A → ℂ) (u : GroupU) :
    star (rho u a *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (rho u⁻¹ a *ᵥ w) := by
  rw [star_mulVec,rho_inv,dotProduct_mulVec]

def tuple (Γ : Menu) (g : GroupU) : EuclideanSpace ℂ (Positions Γ) :=
  WithLp.toLp 2 fun i => drive (Γ.get i.1).slots (Γ.get i.1).val g i.2

def radius (Γ : Menu) := ‖tuple Γ 1‖^2

def overlap (Γ : Menu) (g : GroupU) : ℂ := ⟪tuple Γ g,tuple Γ 1⟫_ℂ

theorem tuple_continuous (Γ : Menu) : Continuous (tuple Γ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => drive_cont _ _ i.2)

theorem overlap_continuous (Γ : Menu) : Continuous (overlap Γ) :=
  (tuple_continuous Γ).inner continuous_const

theorem tuple_one (Γ : Menu) (i : Positions Γ) :
    tuple Γ 1 i = (Γ.get i.1).val i.2 := by simp [tuple,drive_one]

theorem tuple_inner (Γ : Menu) (g u : GroupU) :
    ⟪tuple Γ g,tuple Γ u⟫_ℂ = ∑ i : Fin Γ.length,
      star (drive (Γ.get i).slots (Γ.get i).val g) ⬝ᵥ
        drive (Γ.get i).slots (Γ.get i).val u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm,dotProduct,Fintype.sum_sigma]
  rfl

theorem tuple_move (Γ : Menu) (g u : GroupU) :
    ⟪tuple Γ g,tuple Γ u⟫_ℂ = overlap Γ (u⁻¹ * g) := by
  rw [overlap,tuple_inner,tuple_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [drive_mul,move_across,inv_inv,drive_one,drive,drive]

theorem tuple_norm (Γ : Menu) (g : GroupU) : ‖tuple Γ g‖ = ‖tuple Γ 1‖ := by
  have he := tuple_move Γ g g
  rw [inv_mul_cancel,overlap,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  have ht : ‖tuple Γ g‖^2 = ‖tuple Γ 1‖^2 := by exact_mod_cast he
  nlinarith [norm_nonneg (tuple Γ g),norm_nonneg (tuple Γ 1)]

theorem overlap_le (Γ : Menu) (g : GroupU) : ‖overlap Γ g‖ ≤ radius Γ := by
  apply (norm_inner_le_norm _ _).trans
  rw [tuple_norm,radius,sq]

def deficit (Γ : Menu) (g : GroupU) := radius Γ - (overlap Γ g).re

theorem deficit_nonneg (Γ : Menu) (g : GroupU) : 0 ≤ deficit Γ g :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans (overlap_le _ _))

theorem deficit_eq (Γ : Menu) (u g : GroupU) :
    deficit Γ (u⁻¹*g) = ‖tuple Γ g - tuple Γ u‖^2/2 := by
  rw [norm_sub_sq (𝕜 := ℂ),tuple_move,tuple_norm Γ g,tuple_norm Γ u]
  unfold deficit radius
  change _ = (‖tuple Γ 1‖^2 - 2 * (overlap Γ (u⁻¹*g)).re + _)/2
  ring

theorem deficit_zero (Γ : Menu) (g : GroupU) :
    deficit Γ g = 0 ↔ tuple Γ g = tuple Γ 1 := by
  simpa [sub_eq_zero] using congrArg (· = (0:ℝ)) (deficit_eq Γ 1 g)

theorem tuple_cover (Γ : Menu) : Cover (overlap Γ) (radius Γ) :=
  cover_of_dist _ (tuple_continuous Γ) fun g u => deficit_eq Γ u g

theorem overlap_sum (Γ : Menu) : overlap Γ = fun g =>
    ∑ i : Fin Γ.length, coefficient (drive (Γ.get i).slots (Γ.get i).val) (Γ.get i).val g := by
  funext g
  rw [overlap,tuple_inner]
  simp only [drive_one,coefficient,dotProduct,Pi.star_apply]

theorem overlap_power (k : Subfield ℂ) (Γ : Menu) (n : ℕ) :
    Weight k Γ (fun g => overlap Γ g ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; intro _ _ _ _ h; exact Weight.one h
  | succ n ih =>
    let f (i : Fin Γ.length) := drive (Γ.get i).slots (Γ.get i).val
    have hc : Continuous (fun g => overlap Γ g ^ n) := (overlap_continuous Γ).pow n
    have hd (i : Fin Γ.length) : Draw k Γ (Γ.get i).slots (Γ.get i).val :=
      Draw.named (List.get_mem Γ i)
    have hm (i : Fin Γ.length) : Motion Γ (Γ.get i).slots (f i) :=
      (Live.named (a := (Γ.get i).slots) (x := (Γ.get i).val) (List.get_mem Γ i)).drive _
    have he (g) : overlap Γ g ^ (n + 1) =
        ∑ i, overlap Γ g ^ n * coefficient (f i) (Γ.get i).val g := by
      rw [pow_succ,← Finset.mul_sum]
      exact congrArg (overlap Γ g ^ n * ·) (congrFun (overlap_sum Γ) g)
    simp only [he]
    intro _ _ _ _ h
    exact Weight.sum (fun i => ih.coefficient hc (hm i) (hd i))
      (fun i => hc.mul (continuous_finsetSum _ fun j _ => ((hm i).cont j).star.mul continuous_const)) h

end Holant.Replica

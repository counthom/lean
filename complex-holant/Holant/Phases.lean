import Holant.SmallAngles

/-!
# The scalar product in spectral coordinates

In a basis diagonalizing the compact motion, each coordinate contributes
its squared mass times the opposite phase. The weights on a simple tensor
are sums of signed one-site weights.
-/
open Matrix Filter Topology
open scoped InnerProductSpace Kronecker
noncomputable section
namespace Holant.Replica
open Classical

variable {A : Type}

theorem rotate_entry (t : Angles) (a : Bundle A) (i j : A) :
    rho (rotation t) a i j = if i = j then phase (angle t a i) else 0 := by
  induction a with
  | empty => simp [angle,rho,phase,one_apply]
  | @atom I n s _ _ =>
    cases s <;> simp [rho,rotation,matrices,angle,diagonal_apply,phase_neg]; split <;> simp_all
  | pair a b ha hb =>
    rw [rho,kroneckerMap_apply,ha,hb,angle,phase_add]
    obtain ⟨i,k⟩ := i
    obtain ⟨j,l⟩ := j
    by_cases h : i = j <;> by_cases e : k = l <;> simp [h,e]

theorem rotate_vec [Fintype A] (t : Angles) (a : Bundle A) (v : A → ℂ) (i : A) :
    (rho (rotation t) a *ᵥ v) i = phase (angle t a i) * v i := by
  rw [mulVec,dotProduct,Fintype.sum_eq_single i,rotate_entry,ite_eq_left rfl]
  exact fun j hj => by rw [rotate_entry,ite_eq_right hj.symm,zero_mul]

variable (Γ : Menu)

def theta (t : Angles) (i : Positions Γ) := angle t (Γ.get i.1).slots i.2
def mass (u : GroupU) (i : Positions Γ) := ‖tuple Γ u i‖ ^ 2

theorem mass_sum (u) : ∑ i, mass Γ u i = radius Γ := by
  unfold mass
  rw [← EuclideanSpace.norm_sq_eq,tuple_norm,radius]

theorem tuple_rotated (u : GroupU) (t : Angles) (i : Positions Γ) :
    tuple Γ (rotation t * u) i = phase (theta Γ t i) * tuple Γ u i := by
  simp only [tuple,WithLp.ofLp_toLp,drive_mul,rotate_vec,theta]

theorem rotation_overlap (u : GroupU) (t : Angles) :
    overlap Γ (u * rotation t * u⁻¹) =
      ∑ i : Positions Γ, (mass Γ u⁻¹ i : ℂ) * star (phase (theta Γ t i)) := by
  rw [mul_assoc]
  have hi := tuple_move Γ (rotation t * u⁻¹) u⁻¹
  rw [inv_inv] at hi
  rw [← hi,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,tuple_rotated,star_mul,← mul_assoc,mass]
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem rebuild_list {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : GroupU), overlap Γ (rebuilt g) = overlap Γ g ∧
        ∀ i, |theta Γ (angles g) i| < ε := by
  have he (j : Fin Γ.length) := rebuild_bundle (Γ.get j).slots hε
  filter_upwards [eventually_all.mpr he] with g hg
  have ht : tuple Γ (rebuilt g) = tuple Γ g := by
    apply congrArg (WithLp.toLp 2)
    funext i
    simp only [drive,(hg i.1).1]
  exact ⟨by rw [overlap,overlap,ht],fun i => (hg i.1).2 i.2⟩

/-- Zero mean signed weight in every choice of local orthonormal bases.
Testing single diagonal entries is enough to state the marginal equations. -/
def BalancedList : Prop :=
  ∀ (u : GroupU) (t : Angles), ∑ i, mass Γ u i * theta Γ t i = 0

end Holant.Replica

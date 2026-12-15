import Holant.CompactGroup

/-!
# Averaging over the product of the physical unitary groups

Every averaged tensor belongs to the diagram span. The same remains
true after weighting by any polynomial in scalar products with named
tensors, since a further scalar product is just a legal contraction.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical

variable {A B I : Type} {a : Bundle A} {b : Bundle B}
  {Γ : Menu} {k : Subfield ℂ} {x : A → ℂ} {y : B → ℂ}

theorem Space.pair (h : x ∈ Space k Γ a) (d : Draw k Γ b y) :
    (fun z => x z.1 * y z.2) ∈ Space k Γ (a ⊙ₕ b) := by
  induction h using Submodule.span_induction with
  | mem _ h => exact mem_space (.pair h d)
  | zero => simp; exact (Space k Γ _).zero_mem
  | add v w _ _ hv hw =>
    convert (Space k Γ _).add_mem hv hw using 1
    funext j
    simp only [Pi.add_apply,add_mul]
  | smul z v _ hv =>
    convert (Space k Γ _).smul_mem z hv using 1
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem Space.contract [Fintype B] {v : A × B → ℂ}
    (h : v ∈ Space k Γ (a ⊙ₕ b.dual)) (d : Draw k Γ b y) :
    (fun i => ∑ j, v (i,j) * y j) ∈ Space k Γ a := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    have h' : Draw k Γ (a ⊙ₕ b.dual) _ := h
    have hh := Draw.join h' (Draw.perm (Bundle.Perm.unit _).symm d)
    exact mem_space (Draw.perm (.unit _) hh)
  | zero => simp; exact (Space k Γ _).zero_mem
  | add v w _ _ hv hw =>
    convert (Space k Γ _).add_mem hv hw using 1
    funext j
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  | smul z v _ hv =>
    convert (Space k Γ _).smul_mem z hv using 1
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

variable [Fintype A] [Fintype B] {f : GroupU → A → ℂ} {h : GroupU → B → ℂ}

structure Motion (Γ : Menu) (a : Bundle A) (f : GroupU → A → ℂ) : Prop where
  live : Live Γ a
  cont : ∀ i, Continuous fun g => f g i
  equiv : ∀ u g, f (u*g) = rho u a *ᵥ f g

def drive (a : Bundle A) (v : A → ℂ) (g : GroupU) : A → ℂ := rho g a *ᵥ v

theorem drive_cont (a : Bundle A) (v : A → ℂ) (i : A) : Continuous fun g => drive a v g i :=
  continuous_finsetSum _ fun j _ => (rho_continuous a i j).mul continuous_const

theorem Live.drive (hl : Live Γ a) (v : A → ℂ) : Motion Γ a (Replica.drive a v) :=
  ⟨hl,drive_cont _ _,fun u g => by rw [Replica.drive,Replica.drive,rho_mul,mulVec_mulVec]⟩

theorem Motion.pair (hf : Motion Γ a f) (hh : Motion Γ b h) :
    Motion Γ (a ⊙ₕ b) (fun u z => f u z.1 * h u z.2) := by
  refine ⟨hf.live.pair hh.live,fun _ => (hf.cont _).mul (hh.cont _),?_⟩
  intro u g
  funext z
  rw [hf.equiv,hh.equiv,rho]
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem Motion.dual (hf : Motion Γ a f) : Motion Γ a.dual (fun u i => star (f u i)) := by
  refine ⟨hf.live.dual,fun _ => (hf.cont _).star,?_⟩
  intro u g
  funext i
  rw [hf.equiv,rho_dual]
  simp [mulVec,dotProduct]

theorem Motion.fixed (hf : Motion Γ a f) :
    Fixed a (fun i => avg (fun g => f g i)) := by
  intro u
  funext i
  calc
    _ = avg (fun g => ∑ j, rho u a i j * f g j) := by
      rw [avg_sum (fun j g => rho u a i j * f g j) (fun _ => continuous_const.mul (hf.cont _))]
      simp only [avg_mul,mulVec,dotProduct]
    _ = avg (fun g => f (u*g) i) := by simp only [hf.equiv,mulVec,dotProduct]
    _ = _ := avg_left (fun g => f g i) u

/-- A weight can be used in any boundary with the same menu. -/
def Weight (k : Subfield ℂ) (Γ : Menu) (p : GroupU → ℂ) : Prop :=
  ∀ {I : Type} [Fintype I] {i : Bundle I} {w : GroupU → I → ℂ}, Motion Γ i w →
    (fun j => avg (fun g => w g j * p g)) ∈ Space k Γ i

variable {p q : GroupU → ℂ}
theorem Weight.one : Weight k Γ (fun _ => 1) := by
  intro _ _ _ _ h
  simpa only [mul_one] using h.fixed.diagram (k := k) h.live

theorem Weight.mul (hp : Weight k Γ p) (z : ℂ) : Weight k Γ (fun g => p g * z) := by
  intro _ _ i w hw
  convert (Space k Γ i).smul_mem z (hp hw) using 1
  funext j
  simp only [← mul_assoc,avg_mul',Pi.smul_apply,smul_eq_mul,mul_comm z]

theorem Weight.sum [Fintype I] {p : I → GroupU → ℂ}
    (hp : ∀ i, Weight k Γ (p i)) (hc : ∀ i, Continuous (p i)) :
    Weight k Γ (fun g => ∑ i, p i g) := by
  intro _ _ a w hw
  have he (j) : avg (fun g => w g j * ∑ i, p i g) = ∑ i, avg (fun g => w g j * p i g) := by
    simp only [Finset.mul_sum]
    exact avg_sum _ fun i => (hw.cont j).mul (hc i)
  simp only [he]
  have hs := (Space k Γ a).sum_mem (t := Finset.univ) (fun i _ => hp i hw)
  convert hs using 1
  funext j
  rw [Finset.sum_apply]

def coefficient (h : GroupU → B → ℂ) (y : B → ℂ) (g : GroupU) : ℂ :=
  ∑ j, star (h g j) * y j

theorem Weight.coefficient (hp : Weight k Γ p) (hc : Continuous p) (hh : Motion Γ b h)
    (d : Draw k Γ b y) : Weight k Γ (fun g => p g * Replica.coefficient h y g) := by
  intro _ _ a w hw
  have he := Space.contract (hp (hw.pair hh.dual)) d
  suffices (fun i => avg (fun g => w g i * (p g * Replica.coefficient h y g))) =
      fun i => ∑ j, avg (fun g => w g i * star (h g j) * p g) * y j by
    rw [this]
    exact he
  funext i
  simp only [Replica.coefficient,Finset.mul_sum]
  rw [avg_sum (fun j g => w g i * (p g * (star (h g j) * y j)))
    fun j => (hw.cont _).mul (hc.mul ((hh.cont _).star.mul continuous_const))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← avg_mul']
  apply congrArg avg
  funext g
  ring

end Holant.Replica

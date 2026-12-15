import Holant.ResidualFlagPivot
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Stabilizer invariance of an optimal family of weighted flags

The constraints can depend on the choice of bases but only through
a finite list of support patterns. Within each basis they are closed
and midpoint convex. If the stabilizer spans all endomorphisms on
each individual slot, the minimum-norm traceless flags must be zero.
-/

namespace Holant.Residual.Flags
open Matrix Classical Finset
noncomputable section

abbrev Weights {S : Type} (W : S → Type) := ∀ u, W u → ℝ
abbrev Bases {S : Type} (W : S → Type) (K : Type) [Field K]
    [∀ u, Fintype (W u)] [∀ u, DecidableEq (W u)] := ∀ u, GL (W u) K

variable {S K : Type} {W : S → Type} [Fintype S] [∀ u, Fintype (W u)]

def Traceless (x : Weights W) := ∀ u, ∑ i, x u i = 0

def energy (x : Weights W) : ℝ := ∑ u, ∑ i, (x u i)^2

def middle (x y : Weights W) : Weights W := fun u i => (x u i + y u i) / 2

def permute (x : Weights W) (σ : ∀ u, Equiv.Perm (W u)) : Weights W :=
  fun u => x u ∘ σ u

omit [Fintype S] in
theorem Traceless.permute {x : Weights W} (h : Traceless x) (σ : ∀ u, Equiv.Perm (W u)) :
    Traceless (Flags.permute x σ) := fun u => (Equiv.sum_comp (σ u) (x u)).trans (h u)

theorem energy_permute (x : Weights W) (σ : ∀ u, Equiv.Perm (W u)) :
    energy (permute x σ) = energy x :=
  Finset.sum_congr rfl fun u _ => Equiv.sum_comp (σ u) (fun i => (x u i)^2)

theorem energy_entry (x : Weights W) (u : S) (i : W u) : (x u i)^2 ≤ energy x :=
  (single_le_sum (f := fun j => (x u j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    (single_le_sum (f := fun v => ∑ j, (x v j)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ u))

theorem strict_middle {x y : Weights W} (he : energy y = energy x)
    (h : energy x ≤ energy (middle x y)) : x = y := by
  have hh : energy (x-y) = 2 * energy x + 2 * energy y - 4 * energy (middle x y) := by
    simp only [energy,middle,Pi.sub_apply,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro i _
    ring
  funext u i
  have ht := energy_entry (x-y) u i
  simp only [Pi.sub_apply] at ht
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 2)
  linarith only [ht,hh,he,h,sq_nonneg (x u i - y u i)]

theorem minimize {X : Set (Weights W)} (hc : IsClosed X) (hne : X.Nonempty) :
    ∃ x ∈ X, ∀ y ∈ X, energy x ≤ energy y := by
  obtain ⟨x,hx⟩ := hne
  let c : Weights W := fun _ _ => energy x + 1
  have hb (y : Weights W) (hy : energy y ≤ energy x) : y ∈ Set.Icc (-c) c := by
    constructor <;> intro u i
    · change -(energy x + 1) ≤ y u i
      nlinarith only [energy_entry y u i,hy,sq_nonneg (y u i + 1/2)]
    · change y u i ≤ energy x + 1
      nlinarith only [energy_entry y u i,hy,sq_nonneg (y u i - 1/2)]
  have he : Continuous (energy (W := W)) := by unfold energy; fun_prop
  obtain ⟨z,hz,hmin⟩ := (isCompact_Icc.inter_right hc).exists_isMinOn
    ⟨x,hb x le_rfl,hx⟩ he.continuousOn
  refine ⟨z,hz.2,fun y hy => ?_⟩
  rcases le_total (energy y) (energy x) with h | h
  · exact hmin ⟨hb y h,hy⟩
  · exact le_trans (hmin ⟨hb x le_rfl,hx⟩) h

variable [Field K] [∀ u, DecidableEq (W u)]

def Compatible (x y : Weights W) (A : Bases W K) :=
  ∀ u, Respects (x u) (y u) (A u).val

structure Conditions (C : Bases W K → Set (Weights W)) : Prop where
  finite : (Set.range C).Finite
  closed : ∀ B, IsClosed (C B)
  midpoint : ∀ B x y, x ∈ C B → y ∈ C B → middle x y ∈ C B
  balanced : ∀ B x, x ∈ C B → Traceless x
  adapted : ∀ B A x y, x ∈ C B → Traceless y → Compatible x y A → y ∈ C (A*B)

def Spanning (H : Set (Bases W K)) :=
  ∀ u, Submodule.span K ((fun g : Bases W K => (g u).val) '' H) = ⊤

variable {C : Bases W K → Set (Weights W)} {H : Set (Bases W K)}

namespace Conditions

theorem optimum (h : Conditions C) (hne : ∃ B, (C B).Nonempty) :
    ∃ B x, x ∈ C B ∧ ∀ A y, y ∈ C A → energy x ≤ energy y := by
  have hc := h.finite.isClosed_sUnion (by rintro _ ⟨B,rfl⟩; exact h.closed B)
  obtain ⟨B,x,hx⟩ := hne
  obtain ⟨y,⟨_,⟨A,rfl⟩,hy⟩,hmin⟩ := minimize hc ⟨x,_,⟨B,rfl⟩,hx⟩
  exact ⟨A,y,hy,fun P z hz => hmin z ⟨_,⟨P,rfl⟩,hz⟩⟩

theorem invariant (h : Conditions C) {B : Bases W K} {x : Weights W}
    (hx : x ∈ C B) (hmin : ∀ A y, y ∈ C A → energy x ≤ energy y)
    (g : Bases W K) (hg : x ∈ C (B*g)) : Compatible x x (B*g*B⁻¹) := by
  let A := B*g*B⁻¹
  choose L σ hl he using fun u => Pivot.common (x u) (A u)
  have hy : x ∈ C (L * A * B) := by
    have hh : L * A * B = L * (B*g) := by simp [A,mul_assoc]
    rw [hh]
    exact h.adapted _ _ _ _ hg (h.balanced _ _ hx) (fun u => (hl u).1)
  have hz : permute x σ ∈ C (L * A * B) :=
    h.adapted _ _ _ _ hx ((h.balanced _ _ hx).permute σ) he
  have hm := hmin _ _ (h.midpoint _ _ _ hy hz)
  have hh := strict_middle (energy_permute _ _) hm
  intro u
  have hp : Respects (x u) (x u) ((L u) * A u).val := by
    have eq : x u ∘ σ u = x u := congrFun hh.symm u
    have ht := he u
    rw [eq] at ht
    exact ht
  have hq := hp.mul (hl u).2
  rw [Units.val_mul, ← Matrix.mul_assoc,Units.inv_val,Matrix.one_mul] at hq
  exact hq

end Conditions

namespace Spanning

omit [Fintype S] in
theorem rigid (h : Spanning H) (B : Bases W K) (x : Weights W) (hx : Traceless x)
    (hg : ∀ g ∈ H, Compatible x x (B*g*B⁻¹)) : x = 0 := by
  funext u i
  have ht (X : Matrix (W u) (W u) K) :
      Respects (x u) (x u) ((B u).val * X * (B u).inv) := by
    have hh : X ∈ Submodule.span K ((fun g : Bases W K => (g u).val) '' H) := by simp [h u]
    induction hh using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨g,hg',rfl⟩ := he
      exact hg g hg' u
    | zero => simp [Respects]
    | add X Y _ _ hX hY =>
      rw [Matrix.mul_add,Matrix.add_mul]
      exact hX.add hY
    | smul a X _ hX =>
      rw [Matrix.mul_smul,Matrix.smul_mul]
      exact hX.smul _
  have he (i j : W u) : x u j ≤ x u i := by
    have hh := ht ((B u).inv * Matrix.single i j 1 * (B u).val)
    rw [← Matrix.mul_assoc (B u).val, ← Matrix.mul_assoc (B u).val,
      Units.val_inv,Matrix.one_mul,Matrix.mul_assoc,Units.val_inv,Matrix.mul_one] at hh
    exact hh i j (by simp)
  have ha (j : W u) : x u j = x u i := le_antisymm (he i j) (he j i)
  have hz := hx u
  rw [Finset.sum_congr rfl (fun j _ => ha j),Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr
    (Fintype.card_pos_iff.mpr ⟨i⟩).ne')

end Spanning

theorem Conditions.zero (h : Conditions C) (g : Spanning H)
    (hs : ∀ B, ∀ T ∈ H, C B ⊆ C (B*T)) (hne : ∃ B, (C B).Nonempty) :
    ∃ B, 0 ∈ C B := by
  obtain ⟨B,x,hx,hmin⟩ := h.optimum hne
  have he := g.rigid B x (h.balanced _ _ hx)
    (fun T ht => h.invariant hx hmin T (hs B T ht hx))
  exact ⟨B,he ▸ hx⟩

end
end Holant.Residual.Flags

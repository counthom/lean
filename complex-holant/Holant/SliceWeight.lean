import Holant.SlicesCone
import Holant.ExtendSpectral

/-! # Spectral and linear operations at a common word -/

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant.Replica.SliceMap

variable {A B Z : Type} {a : Bundle A} {b : Bundle B} {z : Bundle Z}
  {Γ : Menu} {k : Subfield ℂ}

theorem transfer {R : Z → Sq (A × B)} (h : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) R) :
    SliceMap k Γ z (ends b) (ends a.dual) (fun t => Holant.transfer (R t)) := by
  unfold SliceMap at h
  rw [Bundle.dual_pair] at h
  unfold SliceMap ends
  rw [Bundle.dual_pair,Bundle.dual_dual]
  exact (h.interchange.perm (.comm _ _)).same (fun _ _ => rfl)

theorem realign {T : Z → Sq (A × A)} (h : SliceMap k Γ z (ends a) (ends a) T) :
    SliceMap k Γ z (a ⊙ₕ a) (a ⊙ₕ a) (fun t => realigned (T t)) := by
  unfold SliceMap at h ⊢
  unfold ends at h
  rw [Bundle.dual_pair, Bundle.dual_dual] at h
  rw [Bundle.dual_pair]
  exact (h.perm (.prod (.refl _) (.comm _ _))).interchange

variable [Fintype A] [DecidableEq A]

theorem act_one {T : Z → Super A B} (h : SliceMap k Γ z (ends b) (ends a) T) :
    SliceMap k Γ z b b (fun t => act (T t) 1) := by
  have hw : Slices k Γ z (ends b ⊙ₕ a.dual ⊙ₕ a.dual.dual) (fun t p => T t p.1 p.2) := h
  apply Slices.same (hw.trace (b := a.dual))
  intro t p
  simp [act,square,mulVec,dotProduct,flat,Fintype.sum_prod_type,one_apply]

variable [Fintype Z] {M N : Z → Sq A}

theorem reweight (h : SliceMap k Γ z a a M) (e : CopyCone k Γ z) (φ : ℂ →*₀ ℂ)
    (w : ∀ t i j, Reweight φ (fun n => (M t ^ (n + 1)) i j) (N t i j)) :
    SliceMap k Γ z a a N := by
  intro p hp
  have u := Reweight.closure (φ := φ) (coord := id)
    (r := fun n (v : Z × A × A) => (M v.1 ^ (n+1)) v.2.1 v.2.2)
    (t := fun v : Z × A × A => N v.1 v.2.1 v.2.2) (fun i => w i.1 i.2.1 i.2.2)
  apply u p
  rintro _ ⟨n,rfl⟩
  exact h.pow e n p hp

theorem support (h : SliceMap k Γ z a a M) (e : CopyCone k Γ z)
    (hm : ∀ t, (M t).IsHermitian) (hn : ∀ t, SupportProjection (M t) (N t)) :
    SliceMap k Γ z a a N :=
  h.reweight e (weight 0) fun t => (hn t).reweight (hm t)

variable {U : Z → Type} [∀ t, Fintype (U t)] [∀ t, DecidableEq (U t)]
  {E : ∀ t, Matrix A (U t) ℂ} {X Y : ∀ t, Sq (U t)}

theorem inverse_quarter
    (h : SliceMap k Γ z a a (fun t => extendBy (E t) (X t))) (e : CopyCone k Γ z)
    (g : ∀ t, Frame (E t)) (p : ∀ t, (X t).PosDef) :
    SliceMap k Γ z a a (fun t => extendBy (E t) (quarter (X t))⁻¹) := by
  have h₁ := h.reweight (N := fun t => extendBy (E t) (CFC.sqrt (X t)))
    e (weight (1/2)) fun t => (g t).extend_sqrt (p t).posSemidef
  have h₂ := h₁.reweight (N := fun t => extendBy (E t) (quarter (X t)))
    e (weight (1/2)) fun t => (g t).extend_sqrt (pd_sqrt (p t)).posSemidef
  exact h₂.reweight e invMonoidWithZeroHom fun t => (g t).extend_inv (quarter_pos (p t))

theorem limit
    (h : SliceMap k Γ z a a (fun t => extendBy (E t) (X t))) (e : CopyCone k Γ z)
    (g : ∀ t, Frame (E t)) (u : ∀ t, Tendsto (fun n : ℕ => X t ^ n) atTop (𝓝 (Y t))) :
    SliceMap k Γ z a a (fun t => extendBy (E t) (Y t)) := by
  intro p hp
  let v (n : ℕ) (r : Z × A × A) := (extendBy (E r.1) (X r.1) ^ (n+1)) r.2.1 r.2.2
  have he : Tendsto v atTop (𝓝 fun r => extendBy (E r.1) (Y r.1) r.2.1 r.2.2) := by
    refine tendsto_pi_nhds.mpr fun r => ?_
    have hc : Continuous (fun H : Sq (U r.1) => extendBy (E r.1) H r.2.1 r.2.2) := by
      unfold extendBy
      fun_prop
    apply (hc.continuousAt.tendsto.comp ((u r.1).comp (tendsto_add_atTop_nat 1))).congr'
    exact Eventually.of_forall fun n => congrArg (fun M : Sq A => M r.2.1 r.2.2)
      ((g r.1).extend_pow _ n).symm
  apply tendsto_nhds_unique (p.continuous_eval.continuousAt.tendsto.comp he)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h.pow e n p hp).symm)

end Holant.Replica.SliceMap

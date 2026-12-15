import Holant.ResidualPresentedAlgebra

/-!
# Specialization of paths and laps on varying matrix algebras

A local transfer sends the concrete image of X to the concrete image
of M X M⁻¹ in a possibly different endomorphism space. The defining
equations and both subspaces are regular through the limit. These data
suffice for any chain of transfers, including a lap and the comparison
of two paths with common endpoints.
-/

namespace Holant.Residual.Detector
open Matrix Module Classical
noncomputable section

variable {K I W U V D E : Type} [Field K] {s : Set K} {z : K}
  [Fintype D] [DecidableEq D]

section Action
variable [Fintype I] [DecidableEq I] (b c d : AlgebraBasis I D K)
  (M N : (Matrix D D K)ˣ)

def action := LinearMap.toMatrix b c (sandwich M.val M.inv)

theorem action_apply (i j) : action b c M i j = c.repr (M.val * b j * M.inv) i := by
  rw [action, LinearMap.toMatrix_apply]; rfl

theorem action_self : action b b M = automorphism b M := Matrix.ext (action_apply b b M)

theorem action_comp : action b d (N * M) = action c d N * action b c M := by
  rw [action, action, action, ← LinearMap.toMatrix_comp]
  apply (LinearMap.toMatrix b d).injective |>.eq_iff.mpr
  apply LinearMap.ext
  intro X
  change N.val * M.val * X * (M.inv * N.inv) = N.val * (M.val * X * M.inv) * N.inv
  simp only [Matrix.mul_assoc]

theorem action_proportional [Nonempty D] :
    action b c M = action b c N ↔ ∃ a : K, a ≠ 0 ∧ M.val = a • N.val := by
  rw [action, action, (LinearMap.toMatrix b c).injective.eq_iff]
  constructor
  · intro h
    have hc (X : Matrix D D K) : X * (N.inv * M.val) = N.inv * M.val * X := by
      have hh := LinearMap.congr_fun h X
      change M.val * X * M.inv = N.val * X * N.inv at hh
      have he := congrArg (fun Z => N.inv * (Z * M.val)) hh
      simp only [Matrix.mul_assoc, M.inv_val, Matrix.mul_one] at he
      rw [← Matrix.mul_assoc N.inv N.val, N.inv_val, Matrix.one_mul] at he
      rw [Matrix.mul_assoc]
      exact he.symm
    obtain ⟨a,ha⟩ := (mem_range_scalar_iff_commute_single'
      (M := N.inv * M.val)).mpr (fun _ _ => hc _)
    have hs : N.inv * M.val = a • (1 : Matrix D D K) := by
      rw [← ha]
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.scalar_apply]
    have hm : M.val = a • N.val := by
      rw [← Matrix.mul_one N.val, ← Matrix.mul_smul, ← hs, ← Matrix.mul_assoc,
        N.val_inv, Matrix.one_mul]
    exact ⟨a, fun hz => M.ne_zero (by rw [hm, hz, zero_smul]), hm⟩
  · rintro ⟨a,_,he⟩
    apply LinearMap.ext
    intro X
    change M.val * X * M.inv = N.val * X * N.inv
    calc
      _ = M.val * X * M.inv * M.val * M.inv := by
        rw [Matrix.mul_assoc _ M.val, M.val_inv, Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_assoc _ M.inv M.val, M.inv_val, Matrix.mul_one]
        conv_rhs => rw [← Matrix.mul_one (N.val * X * N.inv), ← M.val_inv,
          ← Matrix.mul_assoc]
        rw [he, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc _ N.inv N.val, N.inv_val,
          Matrix.mul_one]

end Action

variable [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V]

/-- Every pair of regular concrete frames yields a regular action matrix. -/
structure Passage (s : Set K) (z : K) (A : K → Realization D W K)
    (B : K → Realization D U K) (M : K → (Matrix D D K)ˣ) : Prop where
  source : RegularSpace s z (fun t => (A t).space)
  target : RegularSpace s z (fun t => (B t).space)
  on_subset : ∀ {q : Set K}, q ⊆ s → ∀ {b c : K → AlgebraBasis (D × D) D K},
    Regular q z (fun t => (A t).frame (b t)) →
    Regular q z (fun t => (B t).frame (c t)) →
    Regular q z (fun t => action (b t) (c t) (M t))

namespace Passage

variable {A : K → Realization D W K} {B : K → Realization D U K}
  {C : K → Realization D V K} {M N : K → (Matrix D D K)ˣ}

theorem shrink {q : Set K} (h : Passage s z A B M) (hq : q ⊆ s) : Passage q z A B M :=
  ⟨h.source.shrink hq,h.target.shrink hq,fun ht => h.on_subset (ht.trans hq)⟩

theorem regular (h : Passage s z A B M) {b c : K → AlgebraBasis (D × D) D K}
    (hb : Regular s z (fun t => (A t).frame (b t))) (hc : Regular s z (fun t => (B t).frame (c t))) :
    Regular s z (fun t => action (b t) (c t) (M t)) :=
  h.on_subset (Set.Subset.refl s) hb hc

theorem of_equations [Fintype E] {R : K → Matrix E (U × U) K}
    {T : K → Matrix E (W × W) K}
    (ha : RegularSpace s z (fun t => (A t).space))
    (hb : RegularSpace s z (fun t => (B t).space)) (hR : Regular s z R)
    (hT : Regular s z T) (he : ∀ t ∈ insert z s, ∀ X Y,
      R t *ᵥ (B t).ambient Y = T t *ᵥ (A t).ambient X ↔
      Y = (M t).val * X * (M t).inv) : Passage s z A B M := by
  refine ⟨ha,hb,fun {q} hq {b c} h k => ?_⟩
  apply ((hR.shrink hq).mul k).solve ((hT.shrink hq).mul h)
  · intro x y hxy
    rw [← mulVec_mulVec, ← mulVec_mulVec, Realization.frame_apply,
      Realization.frame_apply] at hxy
    have hh := he z (Set.mem_insert _ _) 0 ((c z).equivFun.symm x - (c z).equivFun.symm y)
    rw [map_sub, mulVec_sub, hxy, sub_self, map_zero, mulVec_zero, Matrix.mul_zero,
      Matrix.zero_mul, sub_eq_zero] at hh
    exact (c z).equivFun.symm.injective (hh.mp rfl)
  · intro t ht
    rw [Matrix.mul_assoc]
    ext x i
    have hh := (he t (Set.insert_subset_insert hq ht) (b t i) _).mpr rfl
    rw [← (B t).frame_repr (c t) ((M t).val * b t i * (M t).inv)] at hh
    simp only [Matrix.mul_apply, action_apply]
    exact congrFun hh x

theorem compose (h : Passage s z A B M) (g : Passage s z B C N) :
    Passage s z A C (fun t => N t * M t) := by
  obtain ⟨b,hb⟩ := Realization.frames h.target
  refine ⟨h.source,g.target,fun {q} hq {a c} ha hc => ?_⟩
  exact ((g.on_subset hq (hb.shrink hq) hc).mul (h.on_subset hq ha (hb.shrink hq))).congr (fun t _ => (action_comp _ _ _ _ _).symm)

theorem projective [Nonempty D] (h : Passage s z A B M) (g : Passage s z A B N)
    (hs : s.Infinite) (he : ∀ t ∈ s, ∃ a : K, a ≠ 0 ∧ (M t).val = a • (N t).val) :
    ∃ a : K, a ≠ 0 ∧ (M z).val = a • (N z).val := by
  obtain ⟨b,hb⟩ := Realization.frames h.source
  obtain ⟨c,hc⟩ := Realization.frames h.target
  exact (action_proportional (b z) (c z) _ _).mp ((h.regular hb hc).same (g.regular hb hc)
    hs (fun t ht => (action_proportional (b t) (c t) _ _).mpr (he t ht)))

theorem trace [Nonempty D] (h : Passage s z A A M) (hs : s.Infinite)
    {P : (Matrix D D K)ˣ} (he : ∀ t ∈ s, ∃ a : K, a ≠ 0 ∧ (M t).val = a • P.val)
    (hr : (Fintype.card D : K) ≠ 0) : P.val.trace = 0 ↔ (M z).val.trace = 0 := by
  obtain ⟨b,hb⟩ := Realization.frames h.source
  exact regular_trace (Realization.regular_table hb) (h.regular hb hb) hs
    (fun t ht => ((action_proportional _ _ _ _).mpr (he t ht)).trans (action_self _ _))
    (action_self _ _) hr

end Passage
end
end Holant.Residual.Detector

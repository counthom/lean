import Holant.SecondOptimum

/-!
# Consequences of both maximal choices on all later enlargements
-/

open Matrix Module
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Δ : Menu} {A I : Type} {a : Bundle A} [Fintype A] [Fintype I]
  {k : Subfield ℂ} {H K : Submodule ℂ (Sq A)} {P : I → Sq A} {n : ℕ}

def RankLimit (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (P : I → Sq A) (n : ℕ) :=
  ∀ (Δ : Menu) (H : Submodule ℂ (Sq A)), Extends k Γ Δ →
    Marked k Δ a P H → Multiplicative H → finrank ℂ (form H).range ≤ n

theorem RankLimit.later (h : RankLimit k Γ a P n) (e : Extends k Γ Δ) :
    RankLimit k Δ a P n := fun _ _ f => h _ _ (e.trans f)

theorem RankLimit.enclose (h : RankLimit k Γ a P n) (e : Extends k Γ Δ)
    (u : Marked k Δ a P H) :
    ∃ K : Submodule ℂ (Sq A), H ≤ K ∧ Marked k Δ a P K ∧ Multiplicative K ∧
      finrank ℂ (form K).range ≤ n := by
  obtain ⟨K,t,m,f⟩ := largest (R := Marked k Δ a P)
    ⟨_,u⟩ (fun _ z => z.toLayer) (fun _ _ z w => z.mul w)
  exact ⟨K,f H u,t,m,h _ K e t m⟩

theorem trace_bound {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (h : finrank ℂ (form K).range ≤ n) (p : U →ₗ[ℂ] Module.Dual ℂ U) (f : U →ₗ[ℂ] K)
    (ht : ∀ X Y, p X Y = ((f X).val * (f Y).val).trace) :
    finrank ℂ p.range ≤ n := by
  have he : finrank ℂ p.range ≤ finrank ℂ ((form K).comp f).range := by
    apply rank_of_factor
    intro X hx
    ext Y
    rw [ht]
    exact DFunLike.congr_fun hx (f Y)
  exact he.trans ((Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans h)

theorem sound_rank (h : Sound H) : finrank ℂ (form H).range = finrank ℂ H := by
  apply LinearMap.finrank_range_of_inj
  intro X Y e
  have he : form H (X-Y) = 0 := by rw [map_sub,e,sub_self]
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact h _ (X-Y).property fun W hw => DFunLike.congr_fun he (⟨W,hw⟩ : H)

variable [DecidableEq A] {S : Subalgebra ℂ (Sq A)}

theorem Axis.limit (h : Axis k Γ a S P) :
    RankLimit k Γ a P (finrank ℂ S) := by
  intro Δ H e u m
  have h1 : (1 : Sq A) ∈ H := h.total ▸ u.mem
  let T := H.toSubalgebra h1 (fun X Y hx hy => m X hx Y hy)
  have hu : Displayed k Δ a T := u.family
  have hc := h.optimal.cap (.enlarge e) hu
  have he : form H = pairing T := rfl
  rw [he]
  exact hc

theorem OptimalPair.limit {L : Submodule ℂ (Sq (A × A))}
    (h : OptimalPair k Γ a S P L) : RankLimit k Γ (a ⊙ₕ a) (double P) (finrank ℂ L) :=
  fun Δ K e u m => h.cap Δ S P K (.enlarge e) ⟨h.axis.keep e,u,m⟩

end Holant.Tower

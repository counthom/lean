import Holant.PhaseBalance
import Holant.PhasePairing

/-!
# Uniform bounded batching and recovery on the original indices

The bound depends on the type and sector alphabet and a local
degree bound, with no bound on the number of copies of a type in
the graph. The matching is chosen independently of the tensor.
-/

open Matrix
noncomputable section
namespace Holant.Measurement
open Classical Tower
variable {Γ Δ : Menu} {k : Subfield ℂ} {W J : Type} [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Nonempty J] {w : Bundle W} {v : J → J ⊕ J → ℤ}
open Closing Residual.Scaling.Words Finset
namespace Batch
variable (I : Type) [Fintype I] [DecidableEq I]

def decode (m : ℕ) (u : I → Fin (2*m+1)) (j : I) := (u j).val - (m : ℤ)

theorem uniform_degree (m : ℕ) :
    ∃ B, ∀ {E X : Type} [Fintype E] [Fintype X] [DecidableEq X]
      (kind : E → I) (pos neg : E → X),
      (∀ x i, |profile kind pos neg x i| ≤ (m : ℤ)) →
      ∃ (a : X → Finset X) (σ : Equiv.Perm E),
        (∀ y, (univ.filter (fun x => a x = a y)).card ≤ B) ∧
        ∀ e, a (neg (σ e)) = a (pos e) ∧ kind (σ e) = kind e := by
  obtain ⟨B,h⟩ := uniform (decode I m)
  refine ⟨B,?_⟩
  intro E X _ _ _ kind pos neg he
  let t (x : X) (i : I) : Fin (2*m+1) :=
    ⟨(profile kind pos neg x i + m).toNat,by have := abs_le.mp (he x i); omega⟩
  refine h kind pos neg t (fun x => ?_)
  funext i
  simp only [decode,t]
  have := abs_le.mp (he x i)
  omega

end Batch

namespace Device
variable {I : Type} [Fintype I] [DecidableEq I] {q : I → Port} (g : ∀ j, Device k Γ (q j).wire v)
  (z : ∀ j, (g j).B)

theorem uniform_value (m : ℕ) :
    ∃ B, ∀ {E X : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
      (t : E → I) (pos neg : E → X), (∀ x i, |Batch.profile t pos neg x i| ≤ (m : ℤ)) →
      ∃ (a : X → Finset X) (σ : Equiv.Perm E) (s : Finset E) (ht : ∀ i, t (σ i) = t i),
        (∀ y, (univ.filter (fun x => a x = a y)).card ≤ B) ∧
        (∀ e, a (neg (σ e)) = a (pos e)) ∧ Starts σ s ∧
        dimensions (fun i => SectorAt g z (t i)) s ≠ 0 ∧
        ∀ T : Open (fun i => (q (t i)).ι),
          (restricted (p := fun i => q (t i)) (fun i => g (t i)) (fun i => z (t i)) T).trace =
            (∑ x, matched (p := fun i => q (t i)) (fun i => g (t i)) (fun i => z (t i)) T σ
              (sizes σ (physical q) t ht) x x) / dimensions (fun i => SectorAt g z (t i)) s := by
  obtain ⟨B,h⟩ := Batch.uniform_degree I m
  refine ⟨B,?_⟩
  intro E X _ _ _ _ t pos neg he
  obtain ⟨a,σ,hb,hp⟩ := h t pos neg he
  obtain ⟨s,hs⟩ := Starts.exist σ
  exact ⟨a,σ,s,fun i => (hp i).2,hb,fun i => (hp i).1,hs,dimensions_ne _ _,
    fun T => ordinary σ g z t (fun i => (hp i).2) T hs⟩

end Device
end Holant.Measurement

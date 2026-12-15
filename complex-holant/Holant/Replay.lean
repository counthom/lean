import Holant.Covariance
import Holant.PolynomialMaps

/-!
# Replaying a wiring tree on another value tuple

Names are indexed by their position, so equal numerical tables need
not stay equal under arbitrary changes of the values. A fixed replay is
polynomial in the whole tuple and equivariant on the orbit.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ : Menu} {k : Subfield ℂ} {A I : Type} {a : Bundle A} {x : A → ℂ}
  {v : Values Γ}

def initial (Γ : Menu) : Values Γ := fun i => (Γ.get i).val
def moved (Γ : Menu) (g : Change) : Values Γ := fun i => g.apply (Γ.get i)
def coords (Γ : Menu) (v : Values Γ) (i : Positions Γ) := v i.1 i.2

@[simp] theorem changed_initial (Γ : Menu) : changed Γ (initial Γ) = Γ := List.ofFn_get _

theorem changed_uses (v w : Values Γ) (n : ℕ) (h : (changed Γ v).uses I n) :
    (changed Γ w).uses I n := by
  obtain ⟨t,ht,hu⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hu⟩

structure Replay (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (F : Values Γ → A → ℂ) : Prop where
  draw : ∀ w, Draw k (changed Γ w) a (F w)
  poly : ∀ i, PolyFn (coords Γ) (fun w => F w i)
  equiv : ∀ g, F (moved Γ g) = g.run a (F (initial Γ))

theorem Replay.source {F : Values Γ → A → ℂ} (h : Replay k Γ a F) :
    Draw k Γ a (F (initial Γ)) := by simpa using h.draw (initial Γ)

def Replayable (k : Subfield ℂ) (Γ : Menu) (v : Values Γ) (a : Bundle A)
    (x : A → ℂ) := ∃ F, Replay k Γ a F ∧ F v = x

theorem name_replay (t : Table) (ht : t ∈ changed Γ v) :
    Replayable k Γ v t.slots t.val := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact ⟨fun w => w i,⟨fun w => .named (List.mem_ofFn.mpr ⟨i,rfl⟩),
    fun j => PolyFn.var (coords Γ) ⟨i,j⟩,fun _ => rfl⟩,rfl⟩

theorem replay (h : Draw k (changed Γ v) a x) : Replayable k Γ v a x := by
  induction h with
  | named ht => exact name_replay _ ht
  | scalar c hc =>
    exact ⟨fun _ _ => c,⟨fun _ => .scalar c hc,fun _ => .const _ _,fun g =>
      (g.scalar _).symm⟩,rfl⟩
  | @wire I _ _ _ n s hu =>
    let := Fintype.ofFinite I
    exact ⟨fun _ j => (1 : Sq I) j.1 j.2,⟨fun w => .wire n s (changed_uses v w n hu),
      fun _ => .const _ _,fun g => (g.wire (.atom I n s)).symm⟩,rfl⟩
  | scale c hc _ ih =>
    obtain ⟨F,hF,rfl⟩ := ih
    refine ⟨fun w i => c * F w i,⟨fun w => .scale c hc (hF.draw w),
      fun i => (PolyFn.const _ c).mul (hF.poly i),fun g => ?_⟩,rfl⟩
    rw [hF.equiv,g.scale]
  | pair _ _ ih ig =>
    obtain ⟨F,hF,rfl⟩ := ih
    obtain ⟨G,hG,rfl⟩ := ig
    refine ⟨fun w i => F w i.1 * G w i.2,⟨fun w => .pair (hF.draw w) (hG.draw w),
      fun i => (hF.poly _).mul (hG.poly _),fun g => ?_⟩,rfl⟩
    rw [hF.equiv,hG.equiv,g.pair]
  | perm p _ ih =>
    obtain ⟨F,hF,rfl⟩ := ih
    refine ⟨_,⟨fun w => .perm p (hF.draw w),fun _ => hF.poly _,fun g => ?_⟩,rfl⟩
    rw [hF.equiv,g.perm p]
  | @trace I _ _ _ _ _ _ ih =>
    obtain ⟨F,hF,rfl⟩ := ih
    refine ⟨fun w i => ∑ j : I, F w (i,j,j),⟨fun w => .trace (hF.draw w),
      fun i => PolyFn.sum (v := fun (w : Values Γ) j => F w (i,j,j)) (fun _ => hF.poly _),
      fun g => ?_⟩,rfl⟩
    rw [hF.equiv,g.trace]
  | @join I _ _ _ _ _ _ _ _ _ _ ih ig =>
    obtain ⟨F,hF,rfl⟩ := ih
    obtain ⟨G,hG,rfl⟩ := ig
    refine ⟨fun w i => ∑ j : I, F w (i.1,j) * G w (j,i.2),
      ⟨fun w => .join (hF.draw w) (hG.draw w),fun i =>
      PolyFn.sum (v := fun (w : Values Γ) j => F w (i.1,j) * G w (j,i.2))
        (fun _ => (hF.poly _).mul (hG.poly _)),fun g => ?_⟩,rfl⟩
    rw [hF.equiv,hG.equiv,g.join]

end Holant.Replica

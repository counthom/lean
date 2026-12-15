import Holant.JointSamples
import Holant.ConeCopies

/-!
# Interpreting tagged systems in physical diagram cones

Tags may name entire bundles of the original system. A single change
of coordinates implements the interpretation for every table.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {A B : Type} {a : Bundle A} {b : Bundle B}

structure TagMap where
  port : ∀ s : Site, Bundle s.ι

namespace TagMap

def lower (p : TagMap) : {A : Type} → Bundle A → Bundle A
  | _, .empty => .empty
  | _, @Bundle.atom I n s f u => (p.port (@Site.mk I n f u)).side s
  | _, .pair i j => p.lower i ⊙ₕ p.lower j

@[simp] theorem pair (p : TagMap) (a : Bundle A) (b : Bundle B) :
    p.lower (a ⊙ₕ b) = p.lower a ⊙ₕ p.lower b := rfl

@[simp] theorem dual (p : TagMap) (a : Bundle A) : p.lower a.dual = (p.lower a).dual := by
  induction a with
  | empty => rfl
  | atom I n s => cases s <;> simp [Bundle.dual,lower]
  | pair a b ha hb => rw [Bundle.dual_pair,pair,ha,hb,pair,Bundle.dual_pair]

theorem perm (p : TagMap) {e : A ≃ B} (h : a.Perm b e) :
    (p.lower a).Perm (p.lower b) e := by
  induction h with
  | refl => exact .refl _
  | comm => exact .comm _ _
  | assoc => exact .assoc _ _ _
  | unit => exact .unit _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ik => exact .trans ih ik
  | prod _ _ ih ik => exact .prod ih ik

end TagMap

structure Models (k : Subfield ℂ) (Γ : Menu) (p : TagMap) (Δ : Menu) (g : Change) : Prop where
  named : ∀ t ∈ Δ, InCone k Γ (p.lower t.slots) (g.run t.slots t.val)
  wire : ∀ {I : Type} [Finite I] [Nonempty I] [DecidableEq I] (n : ℕ) (s : Bool),
    Δ.uses I n → ConeMap k Γ (p.lower (.atom I n s)) (p.lower (.atom I n s)) 1

namespace Models
variable {k k' : Subfield ℂ} {Γ Δ : Menu} {p : TagMap} {g : Change}
  {x : A → ℂ} (h : Models k Γ p Δ g)

include h

theorem draw (hx : Draw k' Δ a x) : InCone k Γ (p.lower a) (g.run a x) := by
  induction hx with
  | named ht => exact h.named _ ht
  | scalar z hz =>
    rw [g.scalar]
    exact (actual (Draw.scalar 1 (one_mem k))).scale z |>.same (fun _ => mul_one z)
  | @wire I _ _ _ n s hu =>
    let := Fintype.ofFinite I
    change InCone _ _ (p.lower (Bundle.atom I n s ⊙ₕ (Bundle.atom I n s).dual))
      (g.run (Bundle.atom I n s ⊙ₕ (Bundle.atom I n s).dual) _)
    rw [g.wire,TagMap.pair,TagMap.dual]
    exact h.wire n s hu
  | scale z _ _ ih =>
    rw [g.scale]
    exact ih.scale z
  | pair _ _ ih ik =>
    rw [g.pair]
    exact ih.pair ik
  | perm he _ ih =>
    rw [g.perm he]
    exact ih.perm (p.perm he)
  | trace _ ih =>
    simp only [TagMap.pair,TagMap.dual] at ih
    rw [g.trace]
    exact ih.trace
  | join _ _ ih ik =>
    rw [TagMap.pair,TagMap.dual] at ih
    rw [g.join]
    exact ih.join ik

theorem cone (hx : InCone k' Δ a x) : InCone k Γ (p.lower a) (g.run a x) := by
  let := @Fintype.ofFinite _ a.finite
  refine Cone.map (F := g.run a) (S := {y | Draw k' Δ a y})
    (T := {y | Draw k Γ (p.lower a) y}) hx ?_ ?_ ?_ (fun _ hy => h.draw hy)
  · intro i
    simp only [g.run_eq,mulVec,dotProduct]
    exact PolyFn.sum (v := fun (y : A → ℂ) j => g.matrix a i j * y j)
      (fun j => (PolyFn.const id _).mul (PolyFn.var id j))
  · rw [g.run_eq,mulVec_zero]
  · exact g.scale a

end Models
end Holant.Replica

import Holant.ReplicaBalance

/-!
# Linear diagram spaces and reversed conjugates

Even when a conjugate has no legal diagram, a span statement for the
names extends to all diagrams. This is the one-replica implication.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {A B C I : Type} {a : Bundle A} {b : Bundle B}
  {Γ : Menu} {k : Subfield ℂ} {x : A → ℂ} {y : B → ℂ}

theorem dual_perm {e : A ≃ B} (h : a.Perm b e) : a.dual.Perm b.dual e := by
  induction h with
  | refl => exact .refl _
  | comm => exact .comm _ _
  | assoc => exact .assoc _ _ _
  | unit => exact .unit _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
  | prod _ _ ih ig => exact ih.prod ig

theorem Space.tensor (h : x ∈ Space k Γ a) (g : y ∈ Space k Γ b) :
    (fun z => x z.1 * y z.2) ∈ Space k Γ (a ⊙ₕ b) := by
  induction g using Submodule.span_induction with
  | mem _ g => exact Space.pair h g
  | zero => simp; exact (Space k Γ _).zero_mem
  | add v w _ _ hv hw =>
    convert (Space k Γ _).add_mem hv hw using 1
    funext j
    simp only [Pi.add_apply,mul_add]
  | smul z v _ hv =>
    convert (Space k Γ _).smul_mem z hv using 1
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem Space.trace [Fintype I] {i : Bundle I} {w : A × I × I → ℂ}
    (h : w ∈ Space k Γ (a ⊙ₕ i ⊙ₕ i.dual)) :
    (fun j => ∑ r, w (j,r,r)) ∈ Space k Γ a := by
  induction h using Submodule.span_induction with
  | mem _ g => exact mem_space (.trace g)
  | zero => simp; exact (Space k Γ _).zero_mem
  | add v w _ _ hv hw =>
    convert (Space k Γ _).add_mem hv hw using 1
    funext j
    simp only [Pi.add_apply,Finset.sum_add_distrib]
  | smul z v _ hv =>
    convert (Space k Γ _).smul_mem z hv using 1
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem Space.join [Fintype I] {i : Bundle I} {u : A × I → ℂ} {v : I × B → ℂ}
    (h : u ∈ Space k Γ (a ⊙ₕ i.dual)) (g : v ∈ Space k Γ (i ⊙ₕ b)) :
    (fun j => ∑ r, u (j.1,r) * v (r,j.2)) ∈ Space k Γ (a ⊙ₕ b) := by
  have e := (Bundle.Perm.assoc a i.dual (b ⊙ₕ i)).trans
    ((Bundle.Perm.prod (.refl a) (((Bundle.Perm.assoc i.dual b i).symm.trans
      (.prod (.comm i.dual b) (.refl i))).trans (.assoc b i.dual i))).trans
      (.symm (.assoc a b (i.dual ⊙ₕ i))))
  have hw := Space.perm e (Space.tensor h (Space.perm (.comm _ _) g))
  exact Space.trace (Space.perm (.prod (.refl _) (.comm _ _)) hw)

theorem BalancedList.reverse (hb : BalancedList Γ) (h : Draw k Γ a x) :
    (fun i => star (x i)) ∈ Space k Γ a.dual := by
  induction h with
  | named ht => exact hb.named k _ ht
  | scalar c hc =>
    have h := (Space k Γ .empty).smul_mem (star c) (mem_space (Draw.scalar 1 k.one_mem))
    convert h using 1 <;> try rfl
    funext i
    simp
  | @wire I _ _ _ n s hu =>
    have h := mem_space (Draw.wire (k := k) n (!s) hu)
    simpa [Bundle.dual,one_apply] using h
  | scale c hc _ ih =>
    convert (Space k Γ _).smul_mem (star c) ih using 1
    funext i
    simp
  | pair _ _ ih ig =>
    convert Space.tensor ih ig using 1 <;> try rfl
    funext i
    simp
  | perm p _ ih => exact Space.perm (dual_perm p) ih
  | trace _ ih =>
    simp only [Bundle.dual_pair] at ih
    simpa only [star_sum] using Space.trace ih
  | join _ _ ih ig =>
    simp only [Bundle.dual_pair] at ih ig
    convert Space.join ih ig using 1 <;> try rfl
    funext i
    simp [mul_comm]

theorem BalancedList.star (hb : BalancedList Γ) (h : x ∈ Space k Γ a) :
    (fun i => star (x i)) ∈ Space k Γ a.dual := by
  induction h using Submodule.span_induction with
  | mem _ g => exact hb.reverse g
  | zero => simp; exact (Space k Γ _).zero_mem
  | add v w _ _ hv hw =>
    convert (Space k Γ _).add_mem hv hw using 1
    funext j
    simp
  | smul z v _ hv =>
    convert (Space k Γ _).smul_mem (Star.star z) hv using 1
    funext j
    simp

end Holant.Replica

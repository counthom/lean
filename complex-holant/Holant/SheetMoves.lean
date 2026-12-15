import Holant.ReadSheets

/-!
# Grouped diagrams and structural permutations
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ Δ : Menu} {A B I : Type} {a : Bundle A} {b : Bundle B} {m : ℕ}
  {x : A → ℂ} {y : B → ℂ} {k : Subfield ℂ} {e : A ≃ B}

theorem live_draw (h : Draw k Γ a x) : Live Γ a := by
  induction h with
  | named ht => exact .named ht
  | scalar => exact fun _ _ h => False.elim h
  | @wire I _ _ _ n s hu =>
    have h : Live Γ (.atom I n s) := by
      intro J j he
      obtain ⟨rfl,rfl⟩ := he
      exact hu
    exact h.pair h.dual
  | scale _ _ _ ih => exact ih
  | pair _ _ ih ig => exact ih.pair ig
  | perm p _ ih => exact ih.perm p
  | trace _ ih => exact ih.left
  | join _ _ ih ig => exact ih.left.pair ig.right

def View.Along (p : View m A) (q : View m B) (e : A ≃ B) :=
  ∃ f : p.ι ≃ q.ι, p.slots.Perm q.slots f ∧ ∀ i j, q.read (e i) j = f (p.read i j)

theorem Codec.along (c : Codec Γ m) (h : a.Perm b e) :
    (c.view a).Along (c.view b) e := by
  induction h with
  | refl => exact ⟨_,.refl _,fun _ _ => rfl⟩
  | comm => exact ⟨_,.comm _ _,fun _ _ => rfl⟩
  | assoc => exact ⟨_,.assoc _ _ _,fun _ _ => rfl⟩
  | unit => exact ⟨_,.unit _,fun _ _ => rfl⟩
  | @symm _ _ _ _ e _ ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨_,hf.symm,fun i j => ?_⟩
    apply f.injective
    rw [← he (e.symm i) j,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  | trans _ _ ih ig =>
    obtain ⟨f,hf,he⟩ := ih
    obtain ⟨g,hg,hg'⟩ := ig
    exact ⟨_,hf.trans hg,fun i j => (hg' _ _).trans (congrArg g (he i j))⟩
  | prod _ _ ih ig =>
    obtain ⟨f,hf,he⟩ := ih
    obtain ⟨g,hg,hg'⟩ := ig
    exact ⟨_,hf.prod hg,fun i j => congrArg₂ Prod.mk (he i.1 j) (hg' i.2 j)⟩

/-- A grouped numerical value must have one common original drawing.
A free scalar may accompany the whole power. -/
def Pure (k : Subfield ℂ) (Γ : Menu) (p : View m A) (x : A → ℂ) : Prop :=
  ∃ (v : p.ι → ℂ) (z : ℂ), Draw k Γ p.slots v ∧
    ∀ i, x i = z * ∏ j, v (p.read i j)

variable {p : View m A} {q : View m B}

theorem Pure.scale (h : Pure k Γ p x) (w : ℂ) : Pure k Γ p (fun i => w*x i) := by
  obtain ⟨v,z,hv,he⟩ := h
  exact ⟨v,w*z,hv,fun i => by simp only [he,mul_assoc]⟩

theorem Pure.pair (h : Pure k Γ p x) (g : Pure k Γ q y) :
    Pure k Γ (p.pair q) (fun i => x i.1 * y i.2) := by
  obtain ⟨v,z,hv,he⟩ := h
  obtain ⟨w,u,hw,hf⟩ := g
  refine ⟨_,z*u,.pair hv hw,fun i => ?_⟩
  simp only [he,hf,View.pair,Finset.prod_mul_distrib]
  ring

theorem Pure.perm (h : Pure k Γ p x) (he : p.Along q e) :
    Pure k Γ q (fun i => x (e.symm i)) := by
  obtain ⟨v,z,hv,hu⟩ := h
  obtain ⟨f,hf,hg⟩ := he
  refine ⟨_,z,.perm hf hv,fun i => ?_⟩
  simp only [hu]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hh := hg (e.symm i) j
  rw [Equiv.apply_symm_apply] at hh
  rw [hh,Equiv.symm_apply_apply]

theorem Pure.wire [Finite I] [Nonempty I] [DecidableEq I] (r : Reader m I)
    (hu : Γ.uses r.src.ι r.src.name) (hr : Function.Injective r.read) (sgn : Bool) :
    Pure k Γ ((r.atom sgn).pair (r.atom (!sgn))) (fun i => (1 : Sq I) i.1 i.2) := by
  refine ⟨_,1,.wire (I := r.src.ι) r.src.name sgn hu,fun i => ?_⟩
  obtain ⟨i,j⟩ := i
  simp only [one_apply,View.pair,Reader.atom,one_mul]
  by_cases h : i = j
  · simp [h]
  rw [ite_eq_right h]
  have he : ¬ ∀ t, r.read i t = r.read j t := fun ht => h (hr (funext ht))
  obtain ⟨t,ht⟩ := not_forall.mp he
  exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)).symm

end Holant.Replica

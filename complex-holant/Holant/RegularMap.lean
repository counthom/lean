import Holant.InvertibleCone

/-!
# Regular maps at a limit point

Only the denominator at the specified point matters. The source set can
have components on which the coordinate formulas have poles.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant

variable {U V : Type*} {A B I : Type} {c : U → A → ℂ} {d : V → B → ℂ}
  {S : Set U} {T : Set V} {x : U} {f g : U → ℂ}

def FractionAt (c : U → A → ℂ) (x : U) (f : U → ℂ) :=
  ∃ p q, PolyFn c p ∧ PolyFn c q ∧ q x ≠ 0 ∧ ∀ t, q t ≠ 0 → f t * q t = p t

theorem PolyFn.fraction (hf : PolyFn c f) (x : U) : FractionAt c x f :=
  ⟨f,fun _ => 1,hf,.const _ _,one_ne_zero,fun _ _ => mul_one _⟩

namespace FractionAt

theorem add (hf : FractionAt c x f) (hg : FractionAt c x g) :
    FractionAt c x (fun y => f y + g y) := by
  obtain ⟨p,q,hp,hq,hx,he⟩ := hf
  obtain ⟨r,s,hr,hs,hy,hd⟩ := hg
  refine ⟨_,_,(hp.mul hs).add (hr.mul hq),hq.mul hs,mul_ne_zero hx hy,?_⟩
  intro t ht
  simp only
  rw [← he t (left_ne_zero_of_mul ht),← hd t (right_ne_zero_of_mul ht)]
  ring

theorem mul (hf : FractionAt c x f) (hg : FractionAt c x g) :
    FractionAt c x (fun y => f y * g y) := by
  obtain ⟨p,q,hp,hq,hx,he⟩ := hf
  obtain ⟨r,s,hr,hs,hy,hd⟩ := hg
  refine ⟨_,_,hp.mul hr,hq.mul hs,mul_ne_zero hx hy,?_⟩
  intro t ht
  simp only
  rw [← he t (left_ne_zero_of_mul ht),← hd t (right_ne_zero_of_mul ht)]
  ring

theorem sum [Fintype I] {v : U → I → ℂ} (h : ∀ i, FractionAt c x (fun y => v y i)) :
    FractionAt c x (fun y => ∑ i, v y i) := by
  classical
  generalize (Finset.univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (PolyFn.const _ _).fraction _
  | @insert i t hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem inverse [Fintype I] [DecidableEq I] {F : U → Sq I}
    (h : ∀ i j, PolyFn c (fun t => F t i j)) (hx : IsUnit (F x)) (i j : I) :
    FractionAt c x (fun t => (F t)⁻¹ i j) := by
  refine ⟨fun t => (F t).adjugate i j,_,?_,PolyFn.det h,
    ((F x).isUnit_iff_isUnit_det.mp hx).ne_zero,?_⟩
  · choose p hp using h
    let M := Matrix.of p
    refine ⟨M.adjugate i j,fun t => ?_⟩
    have he : (eval (c t)).mapMatrix M = F t := by ext a b; exact hp a b t
    change ((eval (c t)).mapMatrix M.adjugate) i j = _
    rw [RingHom.map_adjugate,he]
  intro t ht
  simp only
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
  rw [mul_comm _ ((F t).adjugate _ _),mul_assoc,inv_mul_cancel₀ ht,mul_one]

theorem polynomial {F : U → B → ℂ} (h : ∀ i, FractionAt c x (fun t => F t i))
    (p : MvPolynomial B ℂ) : FractionAt c x (fun t => eval (F t) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact (PolyFn.const _ _).fraction _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (h i)

theorem map {F : U → V} (h : ∀ i, FractionAt c x (fun t => d (F t) i))
    (hx : x ∈ zClosure c S) (hs : ∀ y ∈ S, F y ∈ zClosure d T) :
    F x ∈ zClosure d T := by
  intro p hp
  obtain ⟨u,v,hu,hv,hne,he⟩ := polynomial (F := d ∘ F) h p
  apply (mul_eq_zero.mp _).resolve_right hne
  rw [show eval (d (F x)) p * v x = u x from he x hne]
  refine hu.zero (hv.on_open hx hne) fun y hy => ?_
  simp only [← he y hy.2,Function.comp_apply,hs y hy.1 p hp,zero_mul]

end FractionAt
end Holant

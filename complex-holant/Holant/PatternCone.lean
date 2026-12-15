import Holant.PatternLimit
import Holant.ConeIteration

/-!
# Copy tests in the simultaneous orbit closure of diagram cones

The hidden change on the alphabet may depend polynomially on an
arbitrary list of hidden coordinates. In particular it may use a
change shared with any of the other boundaries.
-/

open Matrix
noncomputable section
namespace Holant
open Replica Jets

variable {A B I H : Type} {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {b : Bundle B}

theorem PolyMatrix.cone {U : Type*} {c : U → I → ℂ} {F : U → Matrix A B ℂ}
    {x : U} {S : Set U} (h : PolyMatrix c F) (hx : x ∈ zClosure c S)
    (hs : ∀ t ∈ S, ConeMap k Γ a b (F t)) : ConeMap k Γ a b (F x) :=
  zClosure_map (F := fun u (i : A × B) => F u i.1 i.2) (fun i => h i.1 i.2) hx hs

namespace Jets.Pattern

def ClosedAux (R : (H → ℂ) → (I → ℂ) → Prop) :=
  let S := {z : H ⊕ I → ℂ | R (z ∘ Sum.inl) (erase z)}
  zClosure id S ⊆ S

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {R : (H → ℂ) → (I → ℂ) → Prop} {g f : (H → ℂ) → Sq A}

def diagrams (k : Subfield ℂ) (Γ : Menu) (a : Bundle A)
    (g f : (H → ℂ) → Sq A) (R : (H → ℂ) → (I → ℂ) → Prop) : Source A I H :=
  fun w P M C x => R w x ∧ f w * g w = 1 ∧
    ConeMap k Γ a a (f w * P * g w) ∧
    ConeMap k Γ a (a ⊙ₕ a) (change (f w) (g w) M) ∧
    ConeMap k Γ a a.dual (cupChange (f w) C)

theorem diagrams_closed (hr : ClosedAux R) (hg : PolyMatrix id g) (hf : PolyMatrix id f) :
    zClosure id (source (diagrams k Γ a g f R)) ⊆ source (diagrams k Γ a g f R) := by
  intro z hz
  let c := (id : (H ⊕ Visible A I → ℂ) → _)
  let w (z : H ⊕ Visible A I → ℂ) := z ∘ Sum.inl
  have lift (F : (H → ℂ) → Sq A) (h : PolyMatrix id F) :
      PolyMatrix c (fun t => F (w t)) := by
    intro i j
    obtain ⟨p,hp⟩ := h i j
    exact ⟨MvPolynomial.rename Sum.inl p,fun t => by
      rw [MvPolynomial.eval_rename]; exact hp (w t)⟩
  have u := lift g hg
  have v := lift f hf
  have p : PolyMatrix c (fun t => block (erase t)) := fun i j => PolyFn.var c (.inr (.inl (i,j)))
  have m : PolyMatrix c (fun t => product (erase t)) :=
    fun i j => PolyFn.var c (.inr (.inr (.inl (j.1,i,j.2))))
  have b : PolyMatrix c (fun t => bowl (erase t)) :=
    fun i j => PolyFn.var c (.inr (.inr (.inr (.inl (i,j)))))
  refine ⟨?_,(v.mul u).equal (.const _ 1) hz (fun _ ht => ht.2.1),
    ((v.mul p).mul u).cone hz (fun _ ht => ht.2.2.1),
    (poly_change v u m).cone hz (fun _ ht => ht.2.2.2.1),
    (poly_cup v b).cone hz (fun _ ht => ht.2.2.2.2)⟩
  let F (t : H ⊕ Visible A I → ℂ) := Sum.elim (w t) (extra (erase t))
  have he : ∀ i, PolyFn c (fun t => F t i) := by
    rintro (i|i)
    · exact PolyFn.var c (.inl i)
    exact PolyFn.var c (.inr (.inr (.inr (.inr i))))
  exact hr (a := F z) (zClosure_map (F := F) he hz (fun t ht => mem_zClosure ht.1))

theorem diagram_laws (hr : ClosedAux R) (hg : PolyMatrix id g) (hf : PolyMatrix id f) :
    Laws (diagrams k Γ a g f R) B := by
  refine ⟨diagrams_closed hr hg hf,?_,?_,?_⟩
  · rintro w P M C x ⟨h,e,p,m,c⟩ n
    refine ⟨h,e,?_,m,c⟩
    rw [← Interaction.pow_sim (mul_eq_one_comm.mp e)]
    exact p.pow n
  · rintro w P M C x ⟨h,e,p,m,c⟩
    obtain ⟨u,v⟩ := p.cut m c
    have t : g w * f w = 1 := mul_eq_one_comm.mp e
    have hl : f w * P * g w * f w = f w * P := by
      rw [Matrix.mul_assoc,t,Matrix.mul_one]
    have hr : g w * (f w * P * g w) = P * g w := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,t,Matrix.one_mul]
    rw [change_comp,hl,hr] at u
    rw [cup_comp,hl] at v
    unfold diagrams
    rw [change_comp,cup_comp]
    exact ⟨h,e,p,u,v⟩
  rintro w J L T C x he ⟨h,e,p,m,c⟩ l
  have t : L * g w * (f w * J) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (g w),mul_eq_one_comm.mp e,Matrix.one_mul,he]
  rw [change_comp] at m
  rw [cup_comp] at c
  rw [diagrams,change_comp,cup_comp]
  refine ⟨h,e,p,?_,c⟩
  have hh := ConeMap.sequence (T := unpack (change (f w * J) (L * g w) (tensor T))) m c l
  rw [sequence_change t] at hh
  exact hh

end Jets.Pattern
end Holant

import Holant.ExposeReturns

/-!
# Grouping independent exposed labels

A packing of the product of two slot lists may be identified with
the product of separate packings by a physical permutation. This
also handles the case of vertices of arity zero.
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {I : Type} [Fintype I] {U D Z : I → Type}
    {u : ∀ i, Bundle (U i)} {d : ∀ i, Bundle (D i)} {z : ∀ i, Bundle (Z i)}
    {k : Subfield ℂ} {Γ : Menu}

theorem label_packing (I : Type) [Fintype I] (Z : I → Type) (z : ∀ i, Bundle (Z i))
    (h : ∀ i, Alphabet k Γ (z i)) :
    ∃ p : Packing z, Alphabet k Γ p.slots := by
  refine Fintype.induction_empty_option (P := fun J => ∀ (T : J → Type) (a : ∀ i, Bundle (T i)),
    (∀ i, Alphabet k Γ (a i)) → ∃ p : Packing a, Alphabet k Γ p.slots)
    (fun J I f e ih Z z h => ?_) (fun Z z h => ?_) (fun J f ih Z z h => ?_) I Z z h
  · let := Fintype.ofEquiv _ e.symm
    obtain ⟨p,hp⟩ := ih (fun j => Z (e j)) (fun j => z (e j)) (fun j => h (e j))
    refine ⟨⟨p.ι,p.slots,(Equiv.piCongrLeft Z e).symm.trans p.place,?_⟩,hp⟩
    intro X g
    exact (p.law (fun x j => g x (e j))).trans (Fintype.sum_equiv e _ _ fun _ => rfl)
  · have : Unique (∀ i, Z i) := ⟨⟨fun i => nomatch i⟩,fun _ => funext fun i => nomatch i⟩
    exact ⟨⟨Unit,.empty,Equiv.ofUnique _ _,by intro _ _; simp [Layout.marks]⟩,Alphabet.empty⟩
  obtain ⟨p,hp⟩ := ih (fun j => Z (some j)) (fun j => z (some j)) (fun j => h (some j))
  refine ⟨⟨Z none × p.ι,z none ⊙ₕ p.slots,Equiv.piOptionEquivProd.trans
    ((Equiv.refl _).prodCongr p.place),?_⟩,(h none).pair hp⟩
  intro X g
  rw [Fintype.sum_option]
  exact congrArg (Layout.marks (z none) (fun x => g x none) + ·) (p.law (fun x j => g x (some j)))

def Packing.together (p : Packing u) (q : Packing d) :
    Packing (fun i => u i ⊙ₕ d i) where
  ι := p.ι × q.ι
  slots := p.slots ⊙ₕ q.slots
  place := {
    toFun := fun a => (p.place (fun i => (a i).1),q.place (fun i => (a i).2))
    invFun := fun b i => (p.place.symm b.1 i,q.place.symm b.2 i)
    left_inv := by intro a; simp
    right_inv := by intro b; simp }
  law := by
    intro X g
    change Layout.marks p.slots (fun x => p.place (fun i => (g x i).1)) +
      Layout.marks q.slots (fun x => q.place (fun i => (g x i).2)) = _
    rw [p.law,q.law]
    simp only [Layout.marks,Finset.sum_add_distrib]

theorem packed_point {v : (∀ i, U i × D i) → ℂ}
    (h : ∃ r : Packing (fun i => u i ⊙ₕ d i), InCone k Γ r.slots (v ∘ r.place.symm))
    (p : Packing u) (q : Packing d) :
    Slices k Γ p.slots q.slots (fun a b => v (fun i => (p.place.symm a i,q.place.symm b i))) := by
  obtain ⟨r,d⟩ := h
  apply (d.perm (r.change (p.together q))).same
  intro t
  simp only [Equiv.symm_trans_apply,Equiv.symm_symm,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

end Holant.Layout

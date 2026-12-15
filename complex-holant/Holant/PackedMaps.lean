import Holant.InputLimit

/-! # Tensoring a dependent family of maps in the diagram cone -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {I : Type} [Fintype I] {U D : I → Type}
    {u : ∀ i, Bundle (U i)} {d : ∀ i, Bundle (D i)} {L : ∀ i, Matrix (U i) (D i) ℂ}
    {k : Subfield ℂ} {Γ : Menu}

private theorem choose_maps (I : Type) [Fintype I] (U D : I → Type)
    (u : ∀ i, Bundle (U i)) (d : ∀ i, Bundle (D i)) (L : ∀ i, Matrix (U i) (D i) ℂ)
    (h : ∀ i, ConeMap k Γ (u i) (d i) (L i)) :
    ∃ (p : Packing u) (q : Packing d), ∃ M, ConeMap k Γ p.slots q.slots M ∧
      ∀ a b, M (p.place a) (q.place b) = across L a b := by
  refine Fintype.induction_empty_option (P := fun J => ∀ (U D : J → Type)
    (u : ∀ i, Bundle (U i)) (d : ∀ i, Bundle (D i)) (L : ∀ i, Matrix (U i) (D i) ℂ),
    (∀ i, ConeMap k Γ (u i) (d i) (L i)) →
      ∃ (p : Packing u) (q : Packing d), ∃ M, ConeMap k Γ p.slots q.slots M ∧
        ∀ a b, M (p.place a) (q.place b) = across L a b)
    (fun J I f e ih U D u d L h => ?_) (fun U D u d L h => ?_)
    (fun J f ih U D u d L h => ?_) I U D u d L h
  · let := Fintype.ofEquiv _ e.symm
    obtain ⟨p,q,M,r,t⟩ := ih (fun j => U (e j)) (fun j => D (e j)) (fun j => u (e j))
      (fun j => d (e j)) (fun j => L (e j)) (fun j => h (e j))
    refine ⟨⟨p.ι,p.slots,(Equiv.piCongrLeft U e).symm.trans p.place,?_⟩,
      ⟨q.ι,q.slots,(Equiv.piCongrLeft D e).symm.trans q.place,?_⟩,M,r,fun a b => ?_⟩
    · intro X g
      exact (p.law (fun x j => g x (e j))).trans (Fintype.sum_equiv e _ _ fun _ => rfl)
    · intro X g
      exact (q.law (fun x j => g x (e j))).trans (Fintype.sum_equiv e _ _ fun _ => rfl)
    exact (t (fun j => a (e j)) (fun j => b (e j))).trans (Fintype.prod_equiv e _ _ fun _ => rfl)
  · have : Unique (∀ i, U i) := ⟨⟨fun i => nomatch i⟩,fun _ => funext fun i => nomatch i⟩
    have : Unique (∀ i, D i) := ⟨⟨fun i => nomatch i⟩,fun _ => funext fun i => nomatch i⟩
    have g := actual (Draw.scalar (Γ := Γ) 1 (k.one_mem))
    refine ⟨⟨Unit,.empty,Equiv.ofUnique _ _,by intro _ _; simp [marks]⟩,
      ⟨Unit,.empty,Equiv.ofUnique _ _,by intro _ _; simp [marks]⟩,of (fun _ _ => 1),
      ?_,fun a b => ?_⟩
    · change InCone k Γ (Bundle.empty ⊙ₕ Bundle.empty) (fun _ => 1)
      exact (g.pair g).same (fun _ => one_mul _)
    simp [across]
  obtain ⟨p,q,M,r,t⟩ := ih (fun j => U (some j)) (fun j => D (some j)) (fun j => u (some j))
    (fun j => d (some j)) (fun j => L (some j)) (fun j => h (some j))
  refine ⟨⟨U none × p.ι,u none ⊙ₕ p.slots,Equiv.piOptionEquivProd.trans
      ((Equiv.refl _).prodCongr p.place),?_⟩,
    ⟨D none × q.ι,d none ⊙ₕ q.slots,Equiv.piOptionEquivProd.trans
      ((Equiv.refl _).prodCongr q.place),?_⟩,_,(h none).kron r,fun a b => ?_⟩
  · intro X g
    rw [Fintype.sum_option]
    exact congrArg (marks (u none) (fun x => g x none) + ·) (p.law (fun x j => g x (some j)))
  · intro X g
    rw [Fintype.sum_option]
    exact congrArg (marks (d none) (fun x => g x none) + ·) (q.law (fun x j => g x (some j)))
  rw [across,of_apply,Fintype.prod_option]
  exact congrArg (L none (a none) (b none) * ·) (t (fun j => a (some j)) (fun j => b (some j)))

theorem packed_maps (h : ∀ i, ConeMap k Γ (u i) (d i) (L i)) :
    ∃ (p : Packing u) (q : Packing d), ConeMap k Γ p.slots q.slots (p.lift q L) := by
  obtain ⟨p,q,M,r,t⟩ := choose_maps I U D u d L h
  refine ⟨p,q,?_⟩
  have e : M = p.lift q L := by
    ext a b
    simpa only [Packing.lift,submatrix_apply,Equiv.apply_symm_apply] using t (p.place.symm a) (q.place.symm b)
  exact e ▸ r

end Holant.Layout

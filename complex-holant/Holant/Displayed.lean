import Holant.OrbitAlgebra

/-!
# Algebras spanned by one exposed family

Products of independent labels contain the two old spans. For any
collection closed under these products a maximal dimension is attained
by a single family, with no bound on the number of labels assumed.
-/

open Matrix Module
noncomputable section
namespace Holant.Replica
open Classical Measurement

variable {Γ Δ : Menu} {A I J : Type} {a : Bundle A} [Fintype A]
  [DecidableEq A] {k : Subfield ℂ} {F : I → Sq A} {G : J → Sq A}
  {S T : Subalgebra ℂ (Sq A)}

def Displayed (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (S : Subalgebra ℂ (Sq A)) :=
  ∃ (I : Type) (_ : Fintype I) (i : Bundle I) (F : I → Sq A),
    Alphabet k Γ i ∧ Exposed k Γ i a F ∧ Spans F S

theorem Displayed.keep (h : Displayed k Γ a S) (e : Extends k Γ Δ) : Displayed k Δ a S := by
  obtain ⟨I,f,i,F,hi,hf,s⟩ := h
  exact ⟨I,f,i,F,hi.keep e,hf.keep e,s⟩

theorem displayed_of_normal [Fintype I] {i : Bundle I} (hi : Alphabet k Γ i)
    (hf : Exposed k Γ i a F) (hn : Normalized F) :
    Displayed k Γ a (Algebra.adjoin ℂ (Set.range F)) :=
  hf.spanning hi hn

theorem displayed_nonempty (h : Has k Γ a 1) : ∃ S, Displayed k Γ a S := by
  refine ⟨_,displayed_of_normal .empty (Exposed.constant h) ?_⟩
  exact Submodule.subset_span (Set.mem_range_self ())

theorem product_contains (s : Spans F S) (t : Spans G T) :
    let V := Submodule.span ℂ (Set.range fun z : I × J => F z.1 * G z.2)
    S.toSubmodule ≤ V ∧ T.toSubmodule ≤ V := by
  dsimp only
  rw [product_range,← Submodule.span_mul_span,s,t]
  constructor
  · intro X hX
    rw [← Matrix.mul_one X]
    exact Submodule.mul_mem_mul hX T.one_mem
  intro X hX
  rw [← Matrix.one_mul X]
  exact Submodule.mul_mem_mul S.one_mem hX

theorem Displayed.sup (h : Displayed k Γ a S) (g : Displayed k Γ a T) :
    Displayed k Γ a (S ⊔ T) := by
  obtain ⟨I,f,i,F,hi,hf,s⟩ := h
  obtain ⟨J,u,j,G,hj,hg,t⟩ := g
  let R := Set.range fun z : I × J => F z.1 * G z.2
  obtain ⟨hs,ht⟩ := product_contains s t
  have he : Algebra.adjoin ℂ R = S ⊔ T := by
    refine le_antisymm (Algebra.adjoin_le ?_) (sup_le ?_ ?_)
    · rintro _ ⟨⟨l,m⟩,rfl⟩
      exact Subalgebra.mul_mem _ ((show S ≤ S ⊔ T from le_sup_left) (s.mem l)) ((show T ≤ S ⊔ T from le_sup_right) (t.mem m))
    · have h₀ : Submodule.span ℂ R ≤ (Algebra.adjoin ℂ R).toSubmodule :=
        Submodule.span_le.mpr fun _ hr => Algebra.subset_adjoin hr
      exact fun _ hx => h₀ (hs hx)
    have h₀ : Submodule.span ℂ R ≤ (Algebra.adjoin ℂ R).toSubmodule :=
      Submodule.span_le.mpr fun _ hr => Algebra.subset_adjoin hr
    exact fun _ hx => h₀ (ht hx)
  rw [← he]
  exact displayed_of_normal (hi.pair hj) (hf.product hg) (hs S.one_mem)

theorem greatest_dimension {P : Subalgebra ℂ (Sq A) → Prop} (h : ∃ S, P S) :
    ∃ S, P S ∧ ∀ T, P T → finrank ℂ T ≤ finrank ℂ S := by
  let d (S : Subalgebra ℂ (Sq A)) := finrank ℂ S
  have hf : (d '' {S | P S}).Finite :=
    (Set.finite_Iic (finrank ℂ (Sq A))).subset (by
      rintro _ ⟨S,_,rfl⟩; exact Submodule.finrank_le S.toSubmodule)
  obtain ⟨S,hs⟩ := h
  obtain ⟨_,⟨T,ht,rfl⟩,hh⟩ := Set.exists_max_image (d '' {S | P S}) id hf
    ⟨_,S,hs,rfl⟩
  exact ⟨T,ht,fun U hu => hh _ ⟨U,hu,rfl⟩⟩

theorem largest_displayed (h : Has k Γ a 1) :
    ∃ S, Displayed k Γ a S ∧ ∀ T, Displayed k Γ a T → T ≤ S := by
  obtain ⟨S,hs,hh⟩ := greatest_dimension (displayed_nonempty h)
  refine ⟨S,hs,fun T ht => ?_⟩
  have he : S.toSubmodule = (S ⊔ T).toSubmodule :=
    Submodule.eq_of_le_of_finrank_le (fun _ hx => (show S ≤ S ⊔ T from le_sup_left) hx)
      (hh _ (hs.sup ht))
  have hl : T.toSubmodule ≤ S.toSubmodule := by
    rw [he]
    exact fun _ hx => (show T ≤ S ⊔ T from le_sup_right) hx
  exact fun _ hx => hl hx

end Holant.Replica

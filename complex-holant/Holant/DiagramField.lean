import Holant.EigenField
import Holant.AdmitMaps
import Holant.ListAction

/-!
# Arithmetic for actual diagrams, including arbitrary scalar gates

Only the entries of names belong to the fixed finitely generated field.
The scalars of a diagram can be removed with one projective rescaling.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Replica

variable {A : Type} {k K : Subfield ℂ} {Γ : Menu} {a : Bundle A} {x : A → ℂ}

theorem Menu.arithmetic (Γ : Menu) : ∃ K : Subfield ℂ, Words.BoundedRoots K ∧ Γ.over K := by
  let f (i : Positions Γ) := (Γ.get i.1).val i.2
  obtain ⟨K,hK,hs⟩ := Words.finite_generators (Finset.univ.image f)
  refine ⟨K,hK,fun t ht i => ?_⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
  exact hs _ (Finset.mem_image.mpr ⟨⟨j,i⟩,Finset.mem_univ _,rfl⟩)

theorem Draw.projective_over (h : Draw k Γ a x) (hg : Γ.over K) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i, c * x i ∈ K := by
  induction h with
  | named ht => exact ⟨1,one_ne_zero,fun i => by rw [one_mul]; exact hg _ ht i⟩
  | scalar z =>
    by_cases hz : z = 0
    · exact ⟨1,one_ne_zero,by simp [hz]⟩
    exact ⟨z⁻¹,inv_ne_zero hz,by simp [hz]⟩
  | wire => exact ⟨1,one_ne_zero,by intro i; simp [one_apply]; split <;> simp⟩
  | scale z _ _ ih =>
    obtain ⟨c,hc,he⟩ := ih
    by_cases hz : z = 0
    · exact ⟨1,one_ne_zero,by simp [hz]⟩
    exact ⟨c*z⁻¹,mul_ne_zero hc (inv_ne_zero hz),fun i => by
      rw [mul_assoc,inv_mul_cancel_left₀ hz]; exact he _⟩
  | pair _ _ ih ih' =>
    obtain ⟨c,hc,h⟩ := ih
    obtain ⟨d,hd,g⟩ := ih'
    exact ⟨c*d,mul_ne_zero hc hd,fun i => by
      rw [mul_mul_mul_comm]; exact K.mul_mem (h _) (g _)⟩
  | perm _ _ ih =>
    obtain ⟨c,hc,h⟩ := ih
    exact ⟨c,hc,fun i => h _⟩
  | trace _ ih =>
    obtain ⟨c,hc,h⟩ := ih
    exact ⟨c,hc,fun i => by rw [Finset.mul_sum]; exact K.sum_mem fun _ _ => h _⟩
  | join _ _ ih ih' =>
    obtain ⟨c,hc,h⟩ := ih
    obtain ⟨d,hd,g⟩ := ih'
    refine ⟨c*d,mul_ne_zero hc hd,fun i => ?_⟩
    rw [Finset.mul_sum]
    exact K.sum_mem fun _ _ => by rw [mul_mul_mul_comm]; exact K.mul_mem (h _) (g _)

namespace Words
variable [Fintype A] [DecidableEq A] {M : Sq A}

def drawnUnits (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : Set (Sq A) :=
  {M | Has k Γ a M ∧ IsUnit M}

theorem drawn_mul : ∀ X ∈ drawnUnits k Γ a, ∀ Y ∈ drawnUnits k Γ a,
    X * Y ∈ drawnUnits k Γ a :=
  fun _ hx _ hy => ⟨HasMap.mul hx.1 hy.1,hx.2.mul hy.2⟩

theorem drawn_uniform (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) :
    ∃ m, 0 < m ∧ Uniform (drawnUnits k Γ a) m := by
  obtain ⟨K,hK,hg⟩ := Γ.arithmetic
  refine uniform_power hK (fun X hx => ?_) (fun _ hx => hx.2)
  obtain ⟨c,hc,h⟩ := hx.1.projective_over hg
  exact ⟨c,hc,fun i j => h (i,j)⟩

theorem word_admits {w : Word A} (ne : w ≠ []) (hw : ∀ t ∈ w, Has k Γ a t.1)
    (h : M ∈ wordClosure w) (ho : Over k M) : Admits k Γ a a M := by
  intro Δ e
  have hm := Move.word (Γ := Δ) a w (fun t ht => (hw t ht).mono e.keep)
    (fun z => (ne z).elim) M h
  have hd : Menu.over (arrow a a M :: Δ) k := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact fun i => ho i.1 i.2
    exact e.over t ht
  exact ⟨_,⟨(Reach.start e.over).next hm hd,List.subset_cons_of_subset _ (List.Subset.refl _)⟩,
    Draw.named List.mem_cons_self⟩

omit [Fintype A] [DecidableEq A] in
theorem cone_nonempty {D : Set (Sq A)} (h : M ∈ cone D) : D.Nonempty := by
  by_contra ht
  have hv := h 1 (by rintro _ ⟨_,X,hx,_⟩; exact (ht ⟨X,hx⟩).elim)
  simp at hv

theorem drawn_admits (h : M ∈ cone (drawnUnits k Γ a)) (ho : Over k M) :
    Admits k Γ a a M := by
  obtain ⟨m,hm,hu⟩ := drawn_uniform k Γ a
  obtain ⟨w,hw,hv⟩ := words drawn_mul (fun _ hx => hx.2) (cone_nonempty h) hm hu
  obtain ⟨Y,hy,hw'⟩ := hv _ h
  refine word_admits (List.cons_ne_nil _ _) (fun t ht => ?_) hw' ho
  rcases List.mem_cons.mp ht with rfl|ht
  · exact hy.1
  exact (hw t ht).1

end Words
end Holant

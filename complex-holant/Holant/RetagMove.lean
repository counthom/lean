import Holant.RetagOrbit

/-! # The six derivation rules commute with permutations of the tags -/

open Matrix
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} {k : Subfield ℂ} {Γ Δ Λ : Menu} {a : Bundle A} {b : Bundle B}
    {σ τ : Equiv.Perm ℕ} {m n : ℕ}

namespace Retag

def erase (σ : Equiv.Perm ℕ) (g : ℕ → ℕ) (i : ℕ) := σ (g (σ.symm i))

theorem erase_fixed (σ : Equiv.Perm ℕ) {g : ℕ → ℕ}
    (h : ∀ i, ¬ Γ.fresh i → g i = i) (i : ℕ) (m : ¬ (Menu.retag σ Γ).fresh i) :
    erase σ g i = i := by
  rw [Menu.fresh_retag] at m
  rw [erase,h _ m,σ.apply_symm_apply]

theorem erase_eq (σ : Equiv.Perm ℕ) (g : ℕ → ℕ) (a : Bundle A) :
    (a.rename σ).rename (erase σ g) = (a.rename g).rename σ := by
  rw [Bundle.rename_comp,Bundle.rename_comp]
  exact congrArg (fun t => a.rename t) (funext fun i => by simp [erase])

theorem fresh (σ : Equiv.Perm ℕ) (h : Γ.fresh n) : (Menu.retag σ Γ).fresh (σ n) := by
  rwa [Menu.fresh_retag,σ.symm_apply_apply]

theorem append (σ : Equiv.Perm ℕ) (Γ Δ : Menu) :
    Menu.retag σ (Γ ++ Δ) = Menu.retag σ Γ ++ Menu.retag σ Δ :=
  List.map_append

end Retag

theorem Move.retag (h : Move k Γ Δ) (σ : Equiv.Perm ℕ) :
    Move k (Menu.retag σ Γ) (Menu.retag σ Δ) := by
  cases h with
  | wiring Δ g fixed draw =>
    refine .wiring _ (Retag.erase σ g) (Retag.erase_fixed σ fixed) ?_
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    change Draw _ _ ((u.slots.rename σ).rename (Retag.erase σ g)) u.val
    rw [Retag.erase_eq]
    exact (draw u hu).retag σ
  | coordinates v hv =>
    rw [← Retag.changed_eq]
    exact .coordinates _ (Retag.closure σ _ hv)
  | word a w hw empty M h =>
    rw [show Menu.retag σ (arrow a a M :: Γ) =
        Table.retag σ (arrow a a M) :: Menu.retag σ Γ from rfl,Table.retag_arrow]
    exact .word _ w (fun t m => HasMap.retag (hw t m) σ) (fun z => HasMap.retag (empty z) σ) M h
  | image a n hn J L e t =>
    rw [Retag.append,retag_image]
    exact .image _ _ (Retag.fresh σ hn) J L e (HasMap.retag t σ)
  | sectors a n hn q hq he Δ ho =>
    rw [Retag.append]
    refine .sectors (a.rename σ) _ (Retag.fresh σ hn) q hq (HasMap.retag he σ) _ ?_
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact (ho _ hu).retag σ
  | unfold a n i j hi hj ne q d e read he hs =>
    rw [Retag.append,retag_unfold]
    refine .unfold (a.rename σ) (σ n) (σ i) (σ j) (Retag.fresh σ hi) (Retag.fresh σ hj)
      (σ.injective.ne ne) q d e ?_ (HasMap.retag he σ) (HasMap.retag hs σ)
    rw [← Table.retag_control]
    exact List.mem_map_of_mem read

end Holant

import Holant.TiedRewire

/-! # Replacing all the slots at a vertex -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica
variable {A B I K : Type} {Γ Δ : Menu}
    {a : Bundle A} {b : Bundle B} {x : A → ℂ} {y : B → ℂ}
variable {r : Scheme K}
variable [Fintype I]

theorem bind_sum {α β : Type*} (f : α → Multiset β) (g : I → Multiset α) :
    (∑ i, g i).bind f = ∑ i, (g i).bind f := by
  let L : Multiset α →+ Multiset β := ⟨⟨fun z => z.bind f,by simp⟩,fun x y => Multiset.add_bind _ _ _⟩
  exact map_sum L _ _

end Holant.Layout.Tied

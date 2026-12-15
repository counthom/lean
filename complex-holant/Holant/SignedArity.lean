import Holant.SignedHolant

/-! # A uniform arity bound reads the number of signed slots, including repeated slots -/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {X E : Type} [Fintype X] [Fintype E] {k : Subfield ℂ}
    {Γ Δ Ω : Menu} {ps qs rs : List Tower.Port} {d n : ℕ}


theorem Bundle.card_marks {A X : Type} (a : Bundle A) (f : X → A) :
    (Layout.marks a f).card = a.wireTypes.length := by
  induction a with
  | empty => rfl
  | atom => rfl
  | pair a b ha hb => simp [Layout.marks,wireTypes,ha,hb]

def Menu.arityBound (Γ : Menu) : ℕ := Γ.toFinset.sup fun t => t.slots.wireTypes.length

namespace SignedInstance
variable (H : SignedInstance Γ X E)

omit [Fintype X] [Fintype E] in
theorem arity_eq (i : X) :
    (H.order i).slots.wireTypes.length = Fintype.card (H.ports i).I := by
  rw [← Bundle.card_marks _ (fun x => (H.order i).place (id x)), (H.order i).law id,
    Multiset.card_sum]
  have u (j : (H.ports i).I) : (Compression.incidence H.types H.ports i j).wireTypes.length = 1 := by
    change ((plus (H.site ((H.ports i).edge j))).side ((H.ports i).sign j)).wireTypes.length = 1
    cases (H.ports i).sign j <;> rfl
  simp [Bundle.card_marks,u]

theorem degree_bound (i : X) :
    H.diagram.arity i ≤ Menu.arityBound Γ := by
  change Fintype.card (H.ports i).I ≤ _
  rw [← H.arity_eq]
  exact Finset.le_sup (f := fun t : Table => t.slots.wireTypes.length)
    (List.mem_toFinset.mpr (H.named i))

end SignedInstance
end Holant

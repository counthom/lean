import Holant.SignedPorts

/-!
# Signed instances with several finite domains

Each vertex is an actual named table in the given list. Its packing
identifies the signed occurrences, respecting all repeated slots.
Exactly one positive and one negative incidence occur on each edge.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {X E : Type} [Fintype X] [Fintype E] {k : Subfield ℂ}
    {Γ Δ Ω : Menu} {ps qs rs : List Tower.Port} {d n : ℕ}

structure SignedInstance (Γ : Menu) (X E : Type) where
  site : E → Replica.Site
  ports : X → Compression.Ports E
  closed : Compression.Closed ports
  order : ∀ i, Layout.Packing (Compression.incidence (fun e => (site e).port) ports i)
  entry : ∀ i, (order i).ι → ℂ
  named : ∀ i, tab (order i).slots (entry i) ∈ Γ

namespace SignedInstance
variable (H : SignedInstance Γ X E)

abbrev types (e : E) := (H.site e).port

def value : ℂ :=
  ∑ z : ∀ e, (H.site e).ι, ∏ i,
    H.entry i ((H.order i).place (fun j => z ((H.ports i).edge j)))

abbrev table : Inputs H.types H.ports :=
  fun i z => H.entry i ((H.order i).place z)

def diagram : Diagram X := ⟨E,H.types,H.ports,H.closed,pack H.types H.ports H.table⟩

theorem scalar : H.diagram.scalar = H.value := by
  change closedValue (pack H.types H.ports H.table) = _
  rw [closedValue,tensor_pack]
  rfl

theorem available : Compression.Available k Γ H.diagram.state := by
  intro i
  refine ⟨H.order i,?_⟩
  have g : Draw k Γ (H.order i).slots (H.entry i) := .named (H.named i)
  apply (actual g).same
  intro a
  change H.entry i a = tensor (pack H.types H.ports H.table) i ((H.order i).place.symm a)
  rw [tensor_pack]
  exact congrArg (H.entry i) ((H.order i).place.apply_symm_apply a).symm

omit [Fintype X] [Fintype E] in
theorem live (e : E) : Live Γ (H.types e).wire := by
  obtain ⟨⟨i,j⟩,r⟩ := H.closed.surjective (e,true)
  obtain ⟨rfl,s⟩ := Prod.mk.inj r
  have g : Draw ⊤ Γ (H.order i).slots (H.entry i) := .named (H.named i)
  have f := Diagram.live_at (p := H.order i) (live_draw g) j
  change (H.ports i).sign j = true at s
  rw [Compression.incidence,s,Bundle.side_t] at f
  exact f

theorem supported : Diagram.SupportedOn k Γ (Menu.ports Γ) H.diagram :=
  ⟨H.available,fun e => Menu.mem_ports (H.site e) (H.live e _ _ ⟨rfl,rfl⟩)⟩

end SignedInstance
end Holant

import Holant.FaceReadouts

/-! # Availability of the exposed vertices for the two measurements -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement
variable {Γ : Menu} {k : Subfield ℂ} {M : Type} {P : M → Port} {I : M → Type}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {L : ∀ i, I i → Sq (P i).ι} (d : ∀ i, Carrier k Γ (P i).wire (L i))
variable {X U : Type} [Fintype X] {S : U → Edge} {Q : U → Port}
    {D : Ops (physicalTypes S) Q}

structure Usable (k : Subfield ℂ) (Γ : Menu) {U : Type} {S : U → Edge} {Q : U → Port}
    (D : Ops (physicalTypes S) Q) : Prop where
  data : ∀ i, ResidualData k Γ (S i).port.wire (S i).sectors
  maps : ∀ i s, ConeMap k Γ ((S i).port.wire.side s) ((Q i).wire.side s) (D i s)

theorem usable_bank : Usable k Γ (adapter d) := by
  refine ⟨fun i => (d i).residual,?_⟩
  intro i s
  cases s
  · exact (coneMap_of_has (d i).put).transpose
  exact coneMap_of_has (d i).read

theorem Usable.combine {A : M → Edge} {B : Ops (physicalTypes A) P}
    (g : Usable k Γ B) (h : Usable k Γ D) : Usable k Γ (ops B D) := by
  constructor
  · rintro (i | i)
    · exact g.data i
    exact h.data i
  rintro (i | i) s
  · exact g.maps i s
  exact h.maps i s

theorem Usable.lift (K : Type) (h : Usable k Γ D) : Usable k Γ (copiedOps K D) :=
  ⟨fun i => h.data i.2,fun i => h.maps i.2⟩

variable [Fintype U] {G : X → Ports U}

omit [Fintype X] [Fintype U] in
theorem Usable.labels (G : X → Ports U) (h : Usable k Γ D) :
    Nonempty (LabelsFor k Γ S G) :=
  choose_labels G (fun i => (h.data i).shown)

theorem Usable.family (p : LabelsFor k Γ S G) (c : Compression.Closed G) {x : State Q G}
    (h : Usable k Γ D) (a : Available k Γ x) :
    Family k Γ _ _ (p.expose (push D x)) :=
  p.family (a.convert h.maps) c h.data

end Holant.Layout.Network.Faces

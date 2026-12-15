import Holant.SignedFormula

/-!
# Unrestricted signed Holant on any finite collection of finite domains

All input tables can be used together. The original signed types,
their identities and the common dimension bound come from the list
itself. There are no additional readiness or fullness hypotheses.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {X E : Type} [Fintype X] [Fintype E] {k : Subfield ℂ}
    {Γ Δ Ω : Menu} {ps qs rs : List Tower.Port} {d n : ℕ}
open Measurement
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {P : Policy k Δ v ps}

namespace Menu

def field (Γ : Menu) : Subfield ℂ :=
  sInf {L : Subfield ℂ | Γ.over L ∧ Complex.I ∈ L ∧ ConjField L}

instance (Γ : Menu) : ConjField (field Γ) where
  closed {z} h := by
    refine Subfield.mem_sInf.mpr fun L m => ?_
    have : ConjField L := m.2.2
    exact ConjField.closed (Subfield.mem_sInf.mp h L m)

abbrev coefficients (Γ : Menu) := relativeField (field Γ)

theorem entries_mem (Γ : Menu) : Γ.over (coefficients Γ) :=
  fun i m j => base_mem (k := field Γ) (Subfield.mem_sInf.mpr fun _ r => r.1 i m j)

theorem imaginary_mem (Γ : Menu) : Complex.I ∈ coefficients Γ :=
  base_mem (k := field Γ) (Subfield.mem_sInf.mpr fun _ r => r.2.1)

end Menu

def SignedEvaluation (k : Subfield ℂ) (Γ : Menu) : Prop :=
  ∃ (Δ : Menu) (qs ls : List Tower.Port) (N : ℕ) (_ : Nonempty (Index (2 * N)))
    (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ)
    (P : Policy k Δ v (qs ++ ls)),
    Passage k Γ Δ ∧ Menu.ports Γ ⊆ qs ∧ Library k Δ (Menu.maxSize Γ) qs ∧
    qs.length ≤ listBound (Menu.maxSize Γ) (Menu.ports Γ) ∧ ThinList k Δ ls ∧
    (∀ p ∈ qs ++ ls, p.size ≤ Menu.maxSize Γ) ∧ 0 < N ∧
    Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧ IntegerRows (2 * N) v ∧
    ∀ {X E : Type} [Fintype X] [Fintype E] (H : SignedInstance Γ X E),
      ∃ t : SignedInstance.Tree P H, t.Formula (Menu.maxSize Γ)

theorem signed_evaluation [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (h : NoQ k Γ) :
    SignedEvaluation k Γ := by
  obtain ⟨Δ,qs,ls,e,a,b,c,r,u⟩ :=
    list_equipment hg h (Menu.maxSize_pos Γ) Menu.size (Menu.ready Γ)
  obtain ⟨N,f,v,z,w,g,o⟩ := u.operations
  obtain ⟨P⟩ := o.policy
  refine ⟨Δ,qs,ls,N,f,v,P,e,a,b,c,r,u.sizes,z,w,g,?_⟩
  intro X E _ _ H
  obtain ⟨t⟩ := SignedInstance.tree e (fun _ m => List.mem_append_left _ (a m)) P H
  exact ⟨t,t.specification u.sizes⟩

def SignedClassification (k : Subfield ℂ) (Γ : Menu) : Prop :=
  (¬Obstruction k Γ ↔ PositiveBlocks k Γ) ∧
  (¬Obstruction k Γ ↔ ThreeGroups k Γ) ∧
  (¬Obstruction k Γ →
    (∃ n ≤ Tower.weight (Menu.ports Γ), Nonempty (Program k Γ (Menu.ports Γ) [] n)) ∧
      SignedEvaluation k Γ)

theorem signed_classification [IsAlgClosed k] [ConjField k] (hg : Γ.over k) :
    SignedClassification k Γ := by
  refine ⟨no_obstruction.trans noQ_iff_blocks,no_obstruction.trans noQ_iff_threeGroups,?_⟩
  intro z
  have h := no_obstruction.mp z
  obtain ⟨m,t⟩ := Tower.compile _ [] hg h (Menu.ready Γ) (by simp [AvailableLines])
  exact ⟨⟨m,t.some.depth,t⟩,signed_evaluation hg h⟩

theorem signed_holant (Γ : Menu) : SignedClassification (Menu.coefficients Γ) Γ :=
  signed_classification (Menu.entries_mem Γ)

theorem algebraic_signed_holant (Γ : Menu) (hg : Γ.over algNumbers) :
    SignedClassification algNumbers Γ := signed_classification hg

end Holant

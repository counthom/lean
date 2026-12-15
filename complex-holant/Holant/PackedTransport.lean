import Holant.PackedRows
import Holant.GraphPorts

/-! # Repacking local changes and the physical erasure of tags -/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {I X A Z : Type} [Fintype I] {U W : I → Type}
  {w : ∀ i, Bundle (W i)} {u : ∀ i, Bundle (U i)} {k : Subfield ℂ}
  {Γ : Menu} {z : Bundle Z}

def expandMark (p : TagMap) (r : Mark X) := marks ((p.port r.site).side r.sign) r.cell

theorem lower_marks (p : TagMap) (a : Bundle A) (f : X → A) :
    marks (p.lower a) f = (marks a f).bind (expandMark p) := by
  induction a with
  | empty => simp [marks,TagMap.lower]
  | atom => simp [marks,TagMap.lower,expandMark]
  | pair a b ha hb =>
    rw [TagMap.pair,marks,marks,Multiset.add_bind]
    exact congrArg₂ (· + ·) (ha _) (hb _)

omit [Fintype I] in
theorem bind_add (p : TagMap) (l : I → Multiset (Mark X)) (s : Finset I) :
    (∑ i ∈ s, l i).bind (expandMark p) = ∑ i ∈ s, (l i).bind (expandMark p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s e h => rw [Finset.sum_insert e,Finset.sum_insert e,Multiset.add_bind,h]

def Packing.lower (q : Packing w) (p : TagMap) : Packing (fun i => p.lower (w i)) where
  ι := q.ι
  slots := p.lower q.slots
  place := q.place
  law f := by simp_rw [lower_marks,q.law,bind_add]

theorem Joint.read {v : Z → (∀ i, W i) → ℂ} (h : Joint k Γ z w v) (q : Packing w) :
    Slices k Γ z q.slots (fun t x => v t (q.place.symm x)) := by
  obtain ⟨p,hp⟩ := h
  apply (hp.perm (p.change q)).same
  intro t i
  simp

variable [DecidableEq I] [∀ i, Fintype (U i)] [∀ i, Fintype (W i)]
    (p : Packing w) (q : Packing u)

theorem Packing.transport {g f : Change} {L J : ∀ i, Matrix (W i) (U i) ℂ}
    (h : ∀ i, g.matrix (w i) * L i * f.matrix (u i) = J i) :
    g.matrix p.slots * p.lift q L * f.matrix q.slots = p.lift q J := by
  have e : (g.matrix p.slots * p.lift q L * f.matrix q.slots).submatrix p.place q.place =
      across J := by
    rw [← submatrix_mul_equiv _ _ _ q.place _,← submatrix_mul_equiv _ _ _ p.place _,
      p.matrix,q.matrix,lift,submatrix_submatrix]
    simp only [Equiv.symm_comp_self,submatrix_id_id,across_mul,h]
  ext i j
  obtain ⟨x,rfl⟩ := p.place.surjective i
  obtain ⟨y,rfl⟩ := q.place.surjective j
  simpa only [lift,submatrix_apply,Equiv.symm_apply_apply] using
    congrArg (fun M => M x y) e

omit [∀ i, Fintype (W i)] in
theorem Packing.act (L : ∀ i, Matrix (W i) (U i) ℂ) (v : q.ι → ℂ) :
    p.lift q L *ᵥ v = (across L *ᵥ (v ∘ q.place)) ∘ p.place.symm :=
  submatrix_mulVec_equiv _ _ _ _

end Holant.Layout

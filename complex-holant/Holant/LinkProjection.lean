import Holant.OpenCut
import Holant.MixingSupport
import Holant.ClassPartitions

/-!
# An actual test for the common support relation

Choose a neutral matrix covering all allowed entries. Its diagonal
version is invertible on the common support. An open determinant test
then gives an actual matrix invertible on the same support, even though
the neutral matrix was only in the cone.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical Words

variable {A : Type} [Fintype A] [DecidableEq A] {k : Subfield ℂ} {Γ : Menu} {a : Bundle A}

def paired (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (i : A × A) := links k Γ a i.1 i.2

theorem CopyCone.covers (hc : CopyCone k Γ a) :
    ∃ X ∈ Neutral k Γ a, ∀ i j, links k Γ a i j → X i j ≠ 0 := by
  let J := Subtype (paired k Γ a)
  obtain ⟨X,hx,he⟩ := (Neutral.prime hc.wire).all_nonzero
    (J := J) (f := fun i M => entries M i.val) (fun i => PolyFn.var entries i.val)
    (fun i => i.property)
  exact ⟨X,hx,fun i j h => he ⟨(i,j),h⟩⟩

theorem CopyCone.test (hc : CopyCone k Γ a) (hg : Γ.over k) :
    Admits k Γ (a ⊙ₕ a) (a ⊙ₕ a) (Cut.Q (paired k Γ a)) := by
  obtain ⟨X,hx,he⟩ := hc.covers
  obtain ⟨T,ht,hs,hh⟩ := hc.component
  let B := paired k Γ a
  let E := Cut.E B
  have hn : Nonempty (Subtype B) := by
    obtain ⟨i⟩ := a.nonempty
    exact ⟨⟨(i,i),(link_equiv hc).refl i⟩⟩
  have hu : IsUnit (Eᴴ*diagonal (flat X)*E) := Cut.diag_unit B (fun i => he i.1 i.2)
  have hv := (det_compress Eᴴ E).on_open (hh X hx)
    (((Eᴴ*diagonal (flat X)*E).isUnit_iff_isUnit_det.mp hu).ne_zero)
  have hne : ∃ Y ∈ T, (Eᴴ*Y*E).det ≠ 0 := by
    by_contra! h
    have := hv 1 (by rintro Z ⟨hz,he'⟩; exact (he' (h Z hz)).elim)
    simp at this
  obtain ⟨Y,hy,hd⟩ := hne
  have hd' : IsUnit (Eᴴ*Y*E) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  rcases ht hy with rfl|hY
  · simp at hd
  exact Cut.projection B hY hg (hs.both hc (mem_zClosure hy)) hd'

def linkSetoid (hc : CopyCone k Γ a) : Setoid A where
  r := links k Γ a
  iseqv := link_equiv hc

def groupOf (hc : CopyCone k Γ a) : A → Quotient (linkSetoid hc) := Quotient.mk _

theorem group_eq (hc : CopyCone k Γ a) {i j : A} :
    groupOf hc i = groupOf hc j ↔ links k Γ a i j := Quotient.eq

theorem CopyCone.blocks (hc : CopyCone k Γ a) (hg : Γ.over k) (i : A) :
    ∃ Δ, Extends k Γ Δ ∧ Has k Δ a (Cut.Q (links k Γ a i)) := by
  have : Nonempty A := a.nonempty
  let := Fintype.ofFinite (Quotient (linkSetoid hc))
  have : Nonempty (Quotient (linkSetoid hc)) := Nonempty.map (groupOf hc) a.nonempty
  have hs : Function.Surjective (groupOf hc) := Quotient.mk_surjective
  have he : paired k Γ a = fun j => groupOf hc j.1 = groupOf hc j.2 := by
    funext j
    exact propext (group_eq hc).symm
  have ht := hc.test hg
  rw [he] at ht
  obtain ⟨Δ,n,e,h⟩ := Cut.labels _ hs hg ht
  have hi : links k Γ a i = fun j => groupOf hc j = groupOf hc i := by
    funext j
    exact propext ((group_eq hc).symm.trans eq_comm)
  rw [hi]
  exact ⟨_,e,h.project (groupOf hc i)⟩

end Holant.Replica

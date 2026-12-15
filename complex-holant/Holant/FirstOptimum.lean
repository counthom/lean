import Holant.TraceCap
import Holant.MeasurementTraceSpan

/-!
# The first optimal algebra, its projection and central controls
-/

open Matrix Module
noncomputable section
namespace Holant.Replica
open Classical Measurement

variable {Γ Δ : Menu} {A : Type} {a : Bundle A} [Fintype A]
  [DecidableEq A] {k : Subfield ℂ} {S T : Subalgebra ℂ (Sq A)}

structure Optimum (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (S : Subalgebra ℂ (Sq A)) :
    Prop where
  showable : Displayed k Γ a S
  faithful : TraceFaithful S
  cap : Cap k Γ a (finrank ℂ S)

theorem Optimum.keep (h : Optimum k Γ a S) (e : Extends k Γ Δ) : Optimum k Δ a S :=
  ⟨h.showable.keep e,h.faithful,Cap.later h.cap (.enlarge e)⟩

theorem Optimum.eq (h : Optimum k Γ a S) (hg : Γ.over k)
    (u : Displayed k Γ a T) (ht : TraceFaithful T) (hle : S ≤ T) : S = T := by
  have hc := h.cap (.enlarge (.start hg)) u
  rw [faithful_rank ht] at hc
  have he : S.toSubmodule = T.toSubmodule := Submodule.eq_of_le_of_finrank_le hle hc
  exact le_antisymm hle (show T.toSubmodule ≤ S.toSubmodule from he.ge)

variable [IsAlgClosed k] [ConjField k]

theorem Displayed.controls (h : Displayed k Γ a S) (d : MatrixSystem S)
    (hg : Γ.over k) (hq : NoQ k Γ) :
    ∃ (Δ : Menu) (n : ℕ) (_ : Nonempty d.X), Extends k Γ Δ ∧
      Has k Δ (ends a) d.proj ∧ Has k Δ (a ⊙ₕ a) (agreement d.central) ∧
      Labels k Δ n a d.central := by
  obtain ⟨I,f,i,F,hi,hf,s⟩ := h
  have e := hf.separates (hi.copies hg) s d.trace_faithful
  obtain ⟨_,P,hp,ht⟩ := hf.trace_projection hg hi hq s e
  obtain ⟨Λ,g,z⟩ := ht.realize hg
  obtain ⟨Δ,n,w,b,hm,r⟩ := d.controls g.over hp z.admits
  rw [d.projection_eq hp] at z
  exact ⟨Δ,n,w,g.trans b,z.keep b,hm,r⟩

theorem first_optimum (hg : Γ.over k) (hq : NoQ k Γ) (h : Has k Γ a 1) :
    ∃ (Δ : Menu) (S : Subalgebra ℂ (Sq A)) (d : MatrixSystem S)
        (n : ℕ) (_ : Nonempty d.X),
      Passage k Γ Δ ∧ Optimum k Δ a S ∧ Has k Δ (ends a) d.proj ∧
      Has k Δ (a ⊙ₕ a) (agreement d.central) ∧ Labels k Δ n a d.central := by
  obtain ⟨Λ,S,e,hs,ht,hc⟩ := maximum hg hq h
  obtain ⟨d⟩ := ht.system
  obtain ⟨Δ,n,u,f,p,m,r⟩ := hs.controls d e.reach.over (hq.later e.reach)
  exact ⟨Δ,S,d,n,u,e.trans (.enlarge f),Optimum.keep ⟨hs,ht,hc⟩ f,p,m,r⟩

theorem Optimum.contains_on_balanced (h : Optimum k Γ a S)
    (hg : Γ.over k) (hq : NoQ k Γ) (hb : BalancedList Γ) (u : Displayed k Γ a T) :
    T ≤ S := by
  have hsup := h.showable.sup u
  have ht : TraceFaithful (S ⊔ T) := by
    obtain ⟨I,f,i,F,hi,hf,s⟩ := hsup
    have e := hb.separates (hf.pin (hi.copies hg)) s.normal
    rw [s.generated] at e
    exact hf.faithful hg hi hq s e
  exact sup_eq_left.mp (h.eq hg hsup ht le_sup_left).symm

end Holant.Replica

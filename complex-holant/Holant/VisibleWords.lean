import Holant.LineControls
import Holant.ReturningRows

/-!
# Restricting the list of sectors at each slot

Keep every word with its original label. Only the sets of sector
indices change. Ordinary slots already use their entire index set.
-/

open Matrix
noncomputable section
namespace Holant.Residual.SectorWords
open Classical Replica Layout Measurement

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {k : Subfield ℂ} {Γ : Menu}
    {F : SectorWords I X}

def Covers (F : SectorWords I X) (i : I) :=
  ∀ s, IsUnit (∑ t, F.rows i s t * (F.rows i s t)ᴴ)

def Regular (F : SectorWords I X) : Prop :=
  ∀ i, F.Covers i ∨ (∀ s, Fintype.card (F.V i s) = 1) ∧ Nonempty X

abbrev Visible (F : SectorWords I X) (i : I) := {s : F.S i // Nonempty (F.At i s)}

abbrev trim (F : SectorWords I X) : SectorWords I X where
  S := F.Visible
  V i s := F.V i s.val
  mark x i := ⟨F.mark x i,⟨x,rfl⟩⟩
  value := F.value
  active := F.active

theorem Covers.hit {i : I} (h : F.Covers i) (s : F.S i) : Nonempty (F.At i s) := by
  by_contra! h0
  exact (h s).ne_zero (Fintype.sum_empty _)

theorem Regular.control (h : F.Regular) (d : F.Display k Γ) (i : I) :
    SlotControl k Γ (d.w i) (fun s : F.Visible i => d.E i s.val) := by
  rcases h i with f|⟨e,_⟩
  · exact (d.ctrl i).restrict _ (fun s => ⟨⟨s,f.hit s⟩,rfl⟩)
  exact (d.ctrl i).lines (fun s => e s.val) (fun s => (d.ctrl i).frame s.val)

def Display.trim (d : F.Display k Γ) (h : F.Regular) : F.trim.Display k Γ where
  W := d.W
  w := d.w
  E i r := d.E i r.val
  ctrl := h.control d
  Z := d.Z
  z := d.z
  labels := d.labels
  v := d.v
  joint := d.joint
  word := d.word
  entry := d.entry

theorem Regular.support (h : F.Regular) : F.trim.Supported := by
  intro i s
  apply supported_of_separation
  intro L hl
  have he (x : F.At i s.val) : L * F.rows i s.val x = 0 := by
    rcases s with ⟨r,hr⟩
    rcases x with ⟨x,hx⟩
    change F.mark x i = r at hx
    subst r
    exact hl ⟨x,rfl⟩
  rcases h i with e|⟨e,_⟩
  · apply (e s.val).mul_right_cancel
    rw [Matrix.zero_mul,Matrix.mul_sum]
    exact Finset.sum_eq_zero fun x _ => by rw [← Matrix.mul_assoc,he,Matrix.zero_mul]
  obtain ⟨x⟩ := s.property
  obtain ⟨c,rfl⟩ := line_scalar (e s.val) L
  have g := he x
  rw [Matrix.smul_mul,Matrix.one_mul] at g
  rw [(smul_eq_zero.mp g).resolve_right (rows_active i s.val x),zero_smul]

theorem Regular.tests (h : F.Regular) (d : F.Display k Γ) : F.trim.Tests :=
  (d.trim h).tests h.support

theorem Regular.full (h : F.Regular) (d : F.Display k Γ) (x : X) (i : I) :
    IsUnit (rowAt (F.value x) i * (rowAt (F.value x) i)ᴴ) := (h.tests d).full x i

theorem Regular.links (h : F.Regular) (d : F.Display k Γ)
    (p : End I) (a : F.S p.1) (b : F.S (other p).1) (x y : F.AtBoth p a b) :
    ∃ c : ℂ, F.link p a b y = c • F.link p a b x := by
  rcases x with ⟨x,rfl,rfl⟩
  obtain ⟨y,hy,hz⟩ := y
  let t : F.trim.AtBoth p (F.trim.mark x p.1) (F.trim.mark x (other p).1) := ⟨x,rfl,rfl⟩
  let u : F.trim.AtBoth p (F.trim.mark x p.1) (F.trim.mark x (other p).1) :=
    ⟨y,Subtype.ext hy,Subtype.ext hz⟩
  have he := (h.tests d).links p _ _ t u
  have e (i : F.S p.1) (j : F.S (other p).1) (v : F.AtBoth p i j) (hi hj) :
      F.trim.link p ⟨i,hi⟩ ⟨j,hj⟩ ⟨v.val,Subtype.ext v.property.1,Subtype.ext v.property.2⟩ =
      F.link p i j v := by
    rcases v with ⟨w,rfl,rfl⟩
    rfl
  obtain ⟨c,hc⟩ := he
  refine ⟨c,?_⟩
  exact (e _ _ ⟨y,hy,hz⟩ (F.trim.mark x p.1).property (F.trim.mark x (other p).1).property).symm.trans hc

end Holant.Residual.SectorWords

import Holant.TiedBoundary

/-! # The grouped and separate images of fresh sites -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica
variable {A B I K : Type} {Γ Δ : Menu}
    {a : Bundle A} {b : Bundle B} {x : A → ℂ} {y : B → ℂ}
variable {r : Scheme K}
variable {X : Type} [Fintype K]

def Image.separate (w : K → Bundle A) : Image K A :=
  let p := Packing.choose w
  ⟨p.ι,p.slots,p.place⟩

def Image.group (a : Bundle (K → A)) : Image K A := ⟨_,a,Equiv.refl _⟩

theorem Image.marks (w : K → Bundle A) (s : Bool) (f : X → K → A) :
    Layout.marks ((Image.separate w).slots.side s) (fun x => (Image.separate w).place (f x)) =
      ∑ j, Layout.marks ((w j).side s) (fun x => f x j) := by
  cases s
  · simp only [Bundle.side_f,dual_marks,Image.separate]
    refine (congrArg (Multiset.map flipMark) ((Packing.choose w).law f)).trans ?_
    rw [map_multi]
  exact (Packing.choose w).law f

omit [Fintype K] in
theorem Image.on_fresh {D : Type} [Fintype D] {W : D → Type}
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (i : D) (s : Bool) (f : X → K → W i) {v : Image K (W i)}
    (h : r (namedSite W i) = v) :
    (Layout.marks ((fresh W i).side s) (fun z : X × K => f z.1 z.2)).bind (replace r) =
      Layout.marks (v.slots.side s) (fun x => v.place (f x)) := by
  subst v
  cases s <;> simp only [Bundle.side_t,Bundle.side_f,fresh,Bundle.dual,Layout.marks,
    Multiset.singleton_bind] <;> rfl

theorem assign_images {D : Type} [Fintype D] {W : D → Type}
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (v : ∀ i, Image K (W i)) :
    ∃ r : Scheme K, ∀ i, r (namedSite W i) = v i :=
  assign (C := fun t => Image K t.ι)
    (fun t => Image.group (.atom _ t.name true)) (distinct (W := W)) v

end Holant.Layout.Tied

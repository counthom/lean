import Holant.PackedLabels

/-! # Projecting all local slots without forgetting the joint label -/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {I : Type} [Fintype I] {U D Z : I → Type}
    {u : ∀ i, Bundle (U i)} {d : ∀ i, Bundle (D i)} {z : ∀ i, Bundle (Z i)}
    {k : Subfield ℂ} {Γ : Menu}
open Measurement Compression

variable [DecidableEq I] [∀ i, Fintype (D i)]

theorem joint_application {A : ∀ i, Z i → Matrix (U i) (D i) ℂ}
    {b : (∀ i, D i) → ℂ}
    (m : ∀ i, SliceMap k Γ (z i) (u i) (d i) (A i))
    (h : ∀ q : Packing d, InCone k Γ q.slots (b ∘ q.place.symm)) (p : Packing z) :
    Joint k Γ p.slots u (fun t => across (fun i => A i (p.place.symm t i)) *ᵥ b) := by
  let L (i : I) : Matrix (Z i × U i) (D i) ℂ := of fun t j => A i t.1 t.2 j
  have g (i : I) : ConeMap k Γ (z i ⊙ₕ u i) (d i) (L i) :=
    (InCone.perm (m i) (Bundle.Perm.assoc _ _ _).symm).same (fun _ => rfl)
  have f := packed_apply g h
  let q := Packing.choose u
  refine ⟨q,?_⟩
  apply (packed_point f p q).same
  intro t r
  rfl

variable {A : Type} [Fintype A] [DecidableEq A] (T : Sectors A)

def sectorRead (r : T.I) (s : Bool) : Matrix (T.V r) A ℂ :=
  if s then T.c.R r else (T.c.E r)ᵀ

def sectorMask (s : Bool) (r : T.I) : Sq A := if s then T.P r else (T.P r)ᵀ

theorem sector_retract (s : Bool) (r : T.I) :
    T.source r s * sectorRead T r s = sectorMask T s r := by
  cases s
  · exact (transpose_mul _ _).symm.trans (congrArg Matrix.transpose (T.laws.proj r))
  exact T.laws.proj r

theorem mask_total (s : Bool) : (∑ r, sectorMask T s r) = 1 := by
  cases s
  · change (∑ r, (T.P r)ᵀ) = 1
    rw [← transpose_sum,T.total,transpose_one]
  exact T.total

theorem mask_slices {a : Bundle A} {l : Bundle T.I} (e : Exposed k Γ l a T.P) (s : Bool) :
    SliceMap k Γ l (a.side s) (a.side s) (sectorMask T s) := by
  cases s
  · unfold SliceMap
    rw [Bundle.side_f,Bundle.dual_dual]
    exact ((actual e).perm (.prod (.refl _) (.comm _ _))).same (fun _ => rfl)
  exact actual e

end Holant.Layout

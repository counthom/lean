import Holant.PowerSlots

/-! # The grouped slot maps are exactly the products of the old maps -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Refinement
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I U X : Type} [Fintype M] [Fintype U] [Fintype X] {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)
    {Q : U → Port} {S : U → Edge} {G : X → Ports (M ⊕ U)}
open Compression.Sheets Tied.Grouped
variable (D : Ops (physicalTypes S) Q)

omit [Fintype M] [Fintype U] in
theorem map_in (i : M) (s : (g (t i)).B) (b : Bool) :
    newMap g t D (.inl i) s b =
      (if b then (g (t i)).powerSpace.read s else ((g (t i)).powerSpace.put s)ᵀ) :=
  (g (t i)).power_at s b

omit [Fintype M] [Fintype U] in
theorem map_out (i : M) (s : (g (t i)).B) (b : Bool) :
    oldMap g t D (.inl i) s b =
      (if b then (g (t i)).S.read s else ((g (t i)).S.put s)ᵀ) :=
  Matrix.mul_one _

omit [Fintype M] [Fintype U] in
theorem map_product (e : M ⊕ U) (s : (before g t S e).sectors.I) (b : Bool)
    (x : J ⊕ J → (before g t S e).sectors.V s)
    (y : J ⊕ J → (oldInput q t Q e).ι) :
    (∏ j : CopiesAt (J ⊕ J) e, newMap g t D (Sheets.edge e j)
      (pick (before g t S) e j s) b (split (J ⊕ J) (before g t S) e s x j)
      (groupedInput g t Q e y j)) =
        ∏ l, oldMap g t D e s b (x l) (y l) := by
  cases e with
  | inl i =>
    have : Unique (CopiesAt (J ⊕ J) (Sum.inl (β := U) i)) := inferInstanceAs (Unique Unit)
    rw [Fintype.prod_unique]
    let d := g (t i)
    change newMap g t D (.inl i) s b x ((doubles d.e).symm y) = _
    erw [map_in g t D i s b,map_out g t D i s b]
    cases b
    · change (∏ l, d.S.put s (doubles d.e ((doubles d.e).symm y) l) (x l)) = _
      erw [(doubles d.e).apply_symm_apply y]
      rfl
    change (∏ l, d.S.read s (x l) (doubles d.e ((doubles d.e).symm y) l)) = _
    erw [(doubles d.e).apply_symm_apply y]
    rfl
  | inr j => rfl

end Holant.Layout.Network.Faces

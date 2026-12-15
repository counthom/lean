import Holant.SlotPacking
import Holant.Moments
import Holant.ResidualAcross

/-!
# Operators in a dependent packing

The same product rule treats finite changes of coordinates and the
first-order changes used for balance.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

abbrev Action := (s : Site) → Bool → Sq s.ι

variable {X I A : Type} [Fintype I] {W : I → Type} {w : ∀ i, Bundle (W i)}

def action (g : Action) : {A : Type} → Bundle A → Sq A
  | _, .empty => 1
  | _, @Bundle.atom I n b f e => g (@Site.mk I n f e) b
  | _, .pair a b => action g a ⊗ₖ action g b

def weight (g : Action) (t : Mark Bool) :=
  g t.site t.sign (t.cell true) (t.cell false)

theorem action_entry (g : Action) (a : Bundle A) (f : Bool → A) :
    action g a (f true) (f false) = ((marks a f).map (weight g)).prod := by
  induction a with
  | empty => simp [marks,action,one_apply]
  | atom => simp [marks,action,weight]
  | pair a b ha hb =>
    rw [action,kroneckerMap_apply,marks,Multiset.map_add,Multiset.prod_add]
    exact congrArg₂ (· * ·) (ha (fun t => (f t).1)) (hb (fun t => (f t).2))

omit [Fintype I] in
theorem mark_product (g : Action) (s : Finset I) (v : I → Multiset (Mark Bool)) :
    ((∑ i ∈ s, v i).map (weight g)).prod = ∏ i ∈ s, ((v i).map (weight g)).prod := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.prod_insert h,Multiset.map_add,Multiset.prod_add,ih]

theorem Packing.action_eq (p : Packing w) (g : Action) (x y : ∀ i, W i) :
    action g p.slots (p.place x) (p.place y) = ∏ i, action g (w i) (x i) (y i) := by
  let f : Bool → ∀ i, W i := fun b => if b then x else y
  have h := action_entry g p.slots (p.place ∘ f)
  change action g p.slots (p.place x) (p.place y) =
    ((marks p.slots (fun t => p.place (f t))).map (weight g)).prod at h
  rw [h,p.law,mark_product]
  exact Finset.prod_congr rfl fun i _ => (action_entry g (w i) (fun b => f b i)).symm

theorem action_change (g : Change) (a : Bundle A) :
    action (fun s => g.atSlot s.ι s.name) a = g.matrix a := by
  induction a with
  | empty | atom => rfl
  | pair a b ha hb => rw [action,ha,hb,Change.matrix]

theorem Packing.matrix (p : Packing w) (g : Change) :
    (g.matrix p.slots).submatrix p.place p.place = across (fun i => g.matrix (w i)) := by
  ext x y
  simp only [submatrix_apply,← action_change,p.action_eq,across,of_apply]

end Holant.Layout

import Holant.RetagDraw

/-! # Renumbering respects a simultaneous coordinate limit of the whole list -/

open Matrix
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} {k : Subfield ℂ} {Γ Δ Λ : Menu} {a : Bundle A} {b : Bundle B}
    {σ τ : Equiv.Perm ℕ} {m n : ℕ}

namespace Retag
open MvPolynomial
variable (σ : Equiv.Perm ℕ)

def change (g : Change) : Change where
  atSlot I n := g.atSlot I (σ.symm n)
  pairing _ _ _ n := g.pairing _ (σ.symm n)

theorem matrix (g : Change) (a : Bundle A) :
    (change σ g).matrix (a.rename σ) = g.matrix a := by
  induction a with
  | empty => rfl
  | atom => simp [Bundle.rename,Change.matrix,change]
  | pair a b ha hb => rw [Bundle.rename,Change.matrix,Change.matrix,ha,hb]

theorem apply (g : Change) (t : Table) :
    (change σ g).apply (Table.retag σ t) = g.apply t := by
  let f := @Fintype.ofFinite t.ι t.slots.finite
  change ((change σ g).matrix (t.slots.rename σ)) *ᵥ t.val = (g.matrix t.slots) *ᵥ t.val
  rw [matrix]

variable (Γ : Menu)

def index (i : Fin (Menu.retag σ Γ).length) : Fin Γ.length :=
  Fin.cast (List.length_map (Table.retag σ)) i

theorem get (i : Fin (Menu.retag σ Γ).length) :
    (Menu.retag σ Γ).get i = Table.retag σ (Γ.get (index σ Γ i)) := by
  exact List.getElem_map (Table.retag σ) (l := Γ) (i := i.val) (h := i.isLt)

theorem same {s t : Table} (h : s = Table.retag σ t) : s.ι = t.ι := by
  subst s
  rfl

def cell (i : Fin (Menu.retag σ Γ).length) (j : ((Menu.retag σ Γ).get i).ι) :
    (Γ.get (index σ Γ i)).ι := cast (same σ (get σ Γ i)) j

def values (v : Values Γ) : Values (Menu.retag σ Γ) :=
  fun i j => v (index σ Γ i) (cell σ Γ i j)

theorem tab_eq {s t : Table} (h : s = Table.retag σ t) (v : t.ι → ℂ) :
    tab s.slots (fun j => v (cast (same σ h) j)) =
      Table.retag σ (tab t.slots v) := by
  subst s
  rfl

theorem changed_eq (v : Values Γ) :
    changed (Menu.retag σ Γ) (values σ Γ v) = Menu.retag σ (changed Γ v) := by
  apply List.ext_getElem (by simp [changed,Menu.retag])
  intro i h j
  simp only [changed,Menu.retag,List.getElem_map,List.getElem_ofFn]
  exact tab_eq σ (get σ Γ ⟨i,by simpa [changed] using h⟩) _

theorem apply_eq {s t : Table} (h : s = Table.retag σ t) (g : Change) (j : s.ι) :
    (change σ g).apply s j = g.apply t (cast (same σ h) j) := by
  subst s
  exact congrFun (apply σ g t) j

theorem values_mem {v : Values Γ} (h : v ∈ orbit Γ) :
    values σ Γ v ∈ orbit (Menu.retag σ Γ) := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨change σ g,funext fun i => funext fun j => apply_eq σ (get σ Γ i) g j⟩

def position (i : Positions (Menu.retag σ Γ)) : Positions Γ :=
  ⟨index σ Γ i.1,cell σ Γ i.1 i.2⟩

theorem pull {Y Z : Type*} {I J : Type} (x : Y → I → ℂ) (z : Z → J → ℂ)
    {S : Set Y} {T : Set Z} (f : Y → Z) (g : J → I) (l : ∀ y, x y ∘ g = z (f y))
    (p : ∀ y ∈ S, f y ∈ T) {y : Y} (h : y ∈ zClosure x S) : f y ∈ zClosure z T := by
  intro u e
  have t := h (MvPolynomial.rename g u)
  simp only [eval_rename,l] at t
  exact t fun a b => e (f a) (p a b)

theorem closure {v : Values Γ} (h : inOrbitClosure Γ v) :
    inOrbitClosure (Menu.retag σ Γ) (values σ Γ v) := by
  exact pull (fun w : Values Γ => fun i : Positions Γ => w i.1 i.2)
    (fun w : Values (Menu.retag σ Γ) => fun i : Positions (Menu.retag σ Γ) => w i.1 i.2)
    (S := orbit Γ) (T := orbit (Menu.retag σ Γ)) (values σ Γ) (position σ Γ)
    (fun _ => rfl) (fun _ b => values_mem σ Γ b) h

end Retag
end Holant

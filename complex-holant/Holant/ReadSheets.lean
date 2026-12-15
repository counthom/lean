import Holant.Sheets

/-!
# Reading grouped bundles

The decoder is total on the syntax. Only live types are used by a drawing.
On these types the assignment map is a bijection.
-/

noncomputable section
namespace Holant.Replica
open Classical

variable {Γ : Menu} {A B I : Type} {a : Bundle A} {b : Bundle B} {m : ℕ}

theorem extend_dependent {α β : Type*} {p : β → Type*} {f : α → β}
    (hf : Function.Injective f) (g : ∀ a, p (f a)) (r : ∀ b, p b) :
    ∃ h : ∀ b, p b, ∀ a, h (f a) = g a := by
  have he (b : β) : ∃ t : p b, ∀ a (e : f a = b), t = e ▸ g a := by
    by_cases h : ∃ a, f a = b
    · obtain ⟨a,rfl⟩ := h
      exact ⟨g a,fun c e => by cases hf e; rfl⟩
    exact ⟨r b,fun a e => (h ⟨a,e⟩).elim⟩
  choose h hh using he
  exact ⟨h,fun a => hh _ _ rfl⟩

structure Reader (m : ℕ) (I : Type) where
  src : Site
  read : I → Fin m → src.ι

structure Codec (Γ : Menu) (m : ℕ) where
  site : (s : Site) → Reader m s.ι
  eq : ∀ s ∈ sites Γ, site (groupedSite Γ m s) = ⟨s,id⟩

theorem Codec.exists_for (Γ : Menu) (m : ℕ) : Nonempty (Codec Γ m) := by
  let f (s : ↥(sites Γ)) := groupedSite Γ m s.val
  have hf : Function.Injective f := by
    intro s t e
    exact Subtype.ext (color_inj s.property t.property (congrArg Site.name e))
  obtain ⟨h,hh⟩ := extend_dependent (p := fun s => Reader m s.ι) hf
    (fun s => ⟨s.val,id⟩) (fun s => ⟨s,fun i _ => i⟩)
  exact ⟨h,fun s hs => hh ⟨s,hs⟩⟩

structure View (m : ℕ) (A : Type) where
  ι : Type
  slots : Bundle ι
  read : A → Fin m → ι

def View.empty (m : ℕ) : View m Unit := ⟨Unit,.empty,fun _ _ => ()⟩
def Reader.atom (r : Reader m A) (b : Bool) : View m A :=
  ⟨r.src.ι,.atom r.src.ι r.src.name b,r.read⟩
def View.pair (p : View m A) (q : View m B) : View m (A × B) :=
  ⟨p.ι × q.ι,p.slots ⊙ₕ q.slots,fun i j => (p.read i.1 j,q.read i.2 j)⟩
def View.dual (p : View m A) : View m A := ⟨p.ι,p.slots.dual,p.read⟩

def Codec.view (c : Codec Γ m) : {A : Type} → Bundle A → View m A
  | _, .empty => .empty m
  | _, @Bundle.atom I n b _ _ => (c.site ⟨I,n⟩).atom b
  | _, .pair a b => (c.view a).pair (c.view b)

variable (c : Codec Γ m)

theorem Codec.dual (a : Bundle A) : c.view a.dual = (c.view a).dual := by
  induction a with
  | empty | atom => rfl
  | pair a b ha hb => rw [Bundle.dual_pair,view,ha,hb]; rfl

theorem Codec.back (h : Live Γ a) :
    c.view (sheets Γ m a).slots = ⟨A,a,(sheets Γ m a).read⟩ := by
  induction a with
  | empty => rfl
  | @atom I n b _ _ =>
    let s : Site := ⟨I,n⟩
    have hs : s ∈ sites Γ := (mem_sites _ _).mpr (h _ _ ⟨rfl,rfl⟩)
    change (c.site (groupedSite Γ m s)).atom b = _
    rw [c.eq s hs]
    rfl
  | pair a b ha hb =>
    change (c.view (sheets Γ m a).slots).pair (c.view (sheets Γ m b).slots) = _
    rw [ha h.left,hb h.right]
    rfl

theorem Codec.valid (s : Site) (h : (grouped Γ m).uses s.ι s.name) :
    Γ.uses (c.site s).src.ι (c.site s).src.name ∧ Function.Bijective (c.site s).read := by
  obtain ⟨r,hr,rfl⟩ := grouped_uses s h
  rw [c.eq r hr]
  exact ⟨(mem_sites _ _).mp hr,Function.bijective_id⟩

theorem Codec.bijective (h : Live (grouped Γ m) a) : Function.Bijective (c.view a).read := by
  induction a with
  | empty => exact (Equiv.arrowPUnitEquivPUnit (Fin m)).symm.bijective
  | @atom I n b _ _ => exact (c.valid ⟨I,n⟩ (h _ _ ⟨rfl,rfl⟩)).2
  | pair a b ha hb =>
    exact (joinRead _ _ _).bijective.comp ((ha h.left).prodMap (hb h.right))

end Holant.Replica

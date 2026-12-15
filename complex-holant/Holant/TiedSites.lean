import Holant.GraphSource
import Holant.PackedTransport
import Holant.TraceVisibility

/-!
# Grouping chosen wires across tied copies

A scheme specifies the image of every atomic wire. An image may
keep the copies separate or put their entire tuple on a single wire.
The same grouping applies at both ends and on all occurrences.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica
variable {A B I K : Type} {Γ Δ : Menu}
    {a : Bundle A} {b : Bundle B} {x : A → ℂ} {y : B → ℂ}

structure Image (K A : Type) where
  ι : Type
  slots : Bundle ι
  place : (K → A) ≃ ι

abbrev Scheme (K : Type) := ∀ s : Site, Image K s.ι

def replace {X : Type} (r : Scheme K) (m : Mark (X × K)) : Multiset (Mark X) :=
  Layout.marks ((r m.site).slots.side m.sign) (fun x => (r m.site).place fun k => m.cell (x,k))

structure Pack (r : Scheme K) (a : Bundle A) extends Image K A where
  law : ∀ {X : Type} (f : X → K → A),
    Layout.marks slots (fun x => place (f x)) =
      (Layout.marks a (fun z : X × K => f z.1 z.2)).bind (replace r)

variable {r : Scheme K}
instance (p : Pack r a) : Fintype p.ι := @Fintype.ofFinite _ p.slots.finite
instance (p : Pack r a) : Nonempty p.ι := p.slots.nonempty
instance (p : Pack r a) : DecidableEq p.ι := Classical.typeDecidableEq _

theorem Pack.change (p q : Pack r a) :
    p.slots.Perm q.slots (p.place.symm.trans q.place) := by
  obtain ⟨e,he,h⟩ := match_marks ((p.law id).trans (q.law id).symm)
  have heq : e = p.place.symm.trans q.place := by
    ext x
    obtain ⟨y,rfl⟩ := p.place.surjective x
    simpa using h y
  rwa [← heq]

def trivialPack (r : Scheme K) : Pack r Bundle.empty where
  ι := Unit
  slots := .empty
  place := Equiv.ofUnique _ _
  law _ := by simp [Layout.marks]

def atom (r : Scheme K) (s : Site) (b : Bool) : Pack r (.atom s.ι s.name b) where
  ι := (r s).ι
  slots := (r s).slots.side b
  place := (r s).place
  law _ := by rw [Layout.marks,Multiset.singleton_bind]; rfl

def both (p : Pack r a) (q : Pack r b) : Pack r (a ⊙ₕ b) where
  ι := p.ι × q.ι
  slots := p.slots ⊙ₕ q.slots
  place := (Equiv.arrowProdEquivProdArrow K (fun _ => A) (fun _ => B)).trans
    (p.place.prodCongr q.place)
  law f := by
    rw [Layout.marks,Layout.marks,Multiset.add_bind]
    exact congrArg₂ (· + ·) (p.law (fun z i => (f z i).1)) (q.law (fun z i => (f z i).2))

def choose (r : Scheme K) : {A : Type} → (a : Bundle A) → Pack r a
  | _, .empty => trivialPack r
  | _, @Bundle.atom I n b _ _ => atom r ⟨I,n⟩ b
  | _, .pair a b => both (choose r a) (choose r b)

end Holant.Layout.Tied

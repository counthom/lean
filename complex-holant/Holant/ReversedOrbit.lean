import Holant.ReadControls

/-!
# A joint presentation of a projection and two labelled controls

The alphabet may change by any invertible map. Each block on the wire
may change independently, provided that change is common to both
families and to every label. This includes the smaller group of changes
induced by tensor powers of a single wire.
-/

open Matrix
noncomputable section
namespace Holant.Reversed
open Replica Jets Residual

abbrev Hidden (A D : Type) {α : Type} (V : α → Type) :=
  (Bool × A × A) ⊕ (Bool × (Σ a, V a × V a)) ⊕ (Bool × A × D × D)
abbrev Fields (A : Type) {α : Type} (V : α → Type) := Bool × FamilyIndex A V

variable {A B D I α : Type} {V : α → Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {d : Bundle D}

def basis (b : Bool) (w : Hidden A D V → ℂ) : Sq A := of fun i j => w (.inl (b,i,j))
def sectorMap (b : Bool) (w : Hidden A D V → ℂ) : Blocks V :=
  fun t => of fun i j => w (.inr (.inl (b,⟨t,i,j⟩)))
def physical (b : Bool) (w : Hidden A D V → ℂ) (i : A) : Sq D :=
  of fun r s => w (.inr (.inr (b,i,r,s)))
def visible (b : Bool) (x : Fields A V → ℂ) (i : A) : Blocks V :=
  fun t => of fun r s => x (b,i,⟨t,r,s⟩)

def witness (g f : Sq A) (P Q : Blocks V) (X Y : A → Sq D) : Hidden A D V → ℂ :=
  Sum.elim (fun t => if t.1 then g t.2.1 t.2.2 else f t.2.1 t.2.2)
    (Sum.elim (fun t => if t.1 then blockEntries P t.2 else blockEntries Q t.2)
      (fun t => if t.1 then labelCells X t.2 else labelCells Y t.2))

def fields (F G : A → Blocks V) : Fields A V → ℂ :=
  fun t => if t.1 then familyEntries F t.2 else familyEntries G t.2

variable [Fintype A] [Fintype D] [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)]

def companions (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (d : Bundle D)
    (c : Cuts D V) (w : Hidden A D V → ℂ) (x : Fields A V → ℂ) :=
  (∀ t, sectorMap true w t * sectorMap false w t = 1) ∧
  ∀ b, ConeFamily k Γ a.dual d (physical b w) ∧
    Presents c (basis false w) (sectorMap true w) (sectorMap false w) (physical b w) (visible b x)

theorem companions_closed (c : Cuts D V) : Pattern.ClosedAux (companions k Γ a d c) := by
  intro z hz
  let u := (id : (Hidden A D V ⊕ Fields A V → ℂ) → _)
  let w (y : Hidden A D V ⊕ Fields A V → ℂ) := y ∘ Sum.inl
  have pm (b : Bool) (t : α) : PolyMatrix u (fun y => sectorMap b (w y) t) :=
    fun r s => PolyFn.var u (.inl (.inr (.inl (b,⟨t,r,s⟩))))
  have pe : PolyMatrix u (fun y => basis false (w y)) :=
    fun i j => PolyFn.var u (.inl (.inl (false,i,j)))
  have px (b : Bool) (i : A) : PolyMatrix u (fun y => physical b (w y) i) :=
    fun r s => PolyFn.var u (.inl (.inr (.inr (b,i,r,s))))
  have pv (b : Bool) (i : A) (t : α) : PolyMatrix u (fun y => visible b (erase y) i t) :=
    fun r s => PolyFn.var u (.inr (b,i,⟨t,r,s⟩))
  refine ⟨fun t => ((pm true t).mul (pm false t)).equal (.const _ 1) hz (fun _ hy => hy.1 t),?_⟩
  intro b
  constructor
  · exact zClosure_map (F := fun y => labelCells (physical b (w y)))
      (fun i => px b i.1 i.2.1 i.2.2) hz (fun _ hy => (hy.2 b).1)
  intro i t
  have h := ((PolyMatrix.const u (c.R t)).mul (poly_read pe (px b) i)).mul (.const _ (c.E t))
  exact (pv b i t).equal (((pm true t).mul h).mul (pm false t)) hz (fun _ hy => (hy.2 b).2 i t)

variable [DecidableEq A] {c : Cuts D V}

def source (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (d : Bundle D) (c : Cuts D V) :=
  Pattern.diagrams k Γ a (basis true) (basis false) (companions k Γ a d c)

theorem source_laws [Fintype B] [DecidableEq B] :
    Pattern.Laws (source k Γ a d c) B := by
  let u := (id : (Hidden A D V → ℂ) → _)
  exact Pattern.diagram_laws (companions_closed c)
    (fun i j => PolyFn.var u (.inl (true,i,j))) (fun i j => PolyFn.var u (.inl (false,i,j)))

def Limit (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (d : Bundle D) (c : Cuts D V)
    (P : Sq A) (M : Pattern.ProductMap A) (C : Sq A) (F G : A → Blocks V) :=
  Pattern.record P M C (fields F G) ∈ Holant.zClosure id (erase '' Pattern.source (source k Γ a d c))

theorem exact_presentation {g f P : Sq A} {M : Pattern.ProductMap A} {C : Sq A}
    {U W : Blocks V} {X Y : A → Sq D} {F G : A → Blocks V}
    (h : f*g = 1) (hu : ∀ t, U t * W t = 1)
    (hp : ConeMap k Γ a a (f * P * g))
    (hm : ConeMap k Γ a (a ⊙ₕ a) (Pattern.change f g M))
    (hc : ConeMap k Γ a a.dual (Pattern.cupChange f C))
    (hx : ConeFamily k Γ a.dual d X) (hy : ConeFamily k Γ a.dual d Y)
    (hf : Presents c f U W X F) (hg : Presents c f U W Y G) :
    Limit k Γ a d c P M C F G := by
  let z := Sum.elim (witness g f U W X Y) (Pattern.record P M C (fields F G))
  exact Holant.mem_zClosure (S := erase '' Pattern.source (source k Γ a d c))
    ⟨z,⟨⟨hu,by rintro (_|_); exact ⟨hy,hg⟩; exact ⟨hx,hf⟩⟩,h,hp,hm,hc⟩,rfl⟩

end Holant.Reversed

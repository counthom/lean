import Holant.ResidualWordSupports

/-!
# Families with sector labels at every site

The index type lists the active words. The physical spaces depend only
on the site and its local sector. Other labels and repeated words are
allowed. The assumption of full support concerns sums over whole sectors.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {I X : Type}

structure SectorWords (I X : Type) where
  S : I → Type
  [sf : ∀ i, Fintype (S i)]
  [sd : ∀ i, DecidableEq (S i)]
  mark : X → ∀ i, S i
  V : ∀ i, S i → Type
  [vf : ∀ i a, Fintype (V i a)]
  [vd : ∀ i a, DecidableEq (V i a)]
  [vn : ∀ i a, Nonempty (V i a)]
  value : ∀ x : X, (∀ i, V i (mark x i)) → ℂ
  active : ∀ x, value x ≠ 0

attribute [instance] SectorWords.sf SectorWords.sd SectorWords.vf SectorWords.vd SectorWords.vn

namespace SectorWords
variable (F : SectorWords I X) [DecidableEq I]

abbrev Local (x : X) (i : I) := F.V i (F.mark x i)
abbrev At (i : I) (a : F.S i) := {x : X // F.mark x i = a}
abbrev AtBoth (p : End I) (a : F.S p.1) (b : F.S (other p).1) :=
  {x : X // F.mark x p.1 = a ∧ F.mark x (other p).1 = b}

def rows (i : I) (a : F.S i) (x : F.At i a) :
    Matrix (F.V i a) (∀ j, Others (F.Local x.1) i j) ℂ :=
  cast (congrArg (fun c => Matrix (F.V i c) (∀ j, Others (F.Local x.1) i j) ℂ) x.2)
    (rowAt (F.value x.1) i)

variable [Fintype I]

def link (p : End I) (a : F.S p.1) (b : F.S (other p).1) (x : F.AtBoth p a b) :
    Sq (F.V p.1 a × F.V (other p).1 b) :=
  cast (congrArg₂ (fun c d => Sq (F.V p.1 c × F.V (other p).1 d)) x.2.1 x.2.2)
    (linkState (F.value x.1) p.1 p.2)

variable [Fintype X]

structure Tests : Prop where
  sites : ∀ i a, FamilyTests (F.rows i a)
  joint : ∀ i a, IsUnit (∑ x : F.At i a, F.rows i a x * (F.rows i a x)ᴴ)
  mixed : ∀ p a b, ∀ x y : F.AtBoth p a b, Crossed (F.link p a b x) (F.link p a b y)

/-- One matrix factor at every directed endpoint of an unordered pair,
specified before any of the word-dependent measurements. -/
structure Frames where
  D : ∀ i, F.S i → Neighbour i → Type
  [df : ∀ i a j, Fintype (D i a j)]
  [dd : ∀ i a j, DecidableEq (D i a j)]
  [dn : ∀ i a j, Nonempty (D i a j)]
  T : ∀ i a j, TraceEmbedding (D i a j) (F.V i a)
  U : ∀ i a, TensorFrame (T i a)
  represents : ∀ x i j, Realizes (T i (F.mark x i) j) (ToSlot (rowAt (F.value x) i) j)

attribute [instance] Frames.df Frames.dd Frames.dn

namespace Tests
variable {F} (h : Tests F)
include h

theorem full (x : X) (i : I) :
    IsUnit (rowAt (F.value x) i * (rowAt (F.value x) i)ᴴ) :=
  (h.sites i (F.mark x i)).full (h.joint i (F.mark x i)) ⟨x, rfl⟩

theorem slot (x : X) (i : I) : SlotTests (rowAt (F.value x) i) :=
  (h.sites i (F.mark x i)).partitions ⟨x, rfl⟩

theorem links (p : End I) (a : F.S p.1) (b : F.S (other p).1) (x y : F.AtBoth p a b) :
    ∃ c : ℂ, F.link p a b y = c • F.link p a b x := by
  obtain ⟨x, hx, hx'⟩ := x
  subst a b
  exact link_compare p.1 p.2 (h.full x _) (h.full x _) (h.slot x _) (h.mixed p _ _ ⟨x, rfl, rfl⟩ y)

theorem frames : Nonempty F.Frames := by
  choose D e s n T ht hu using fun i a => (h.sites i a).decomposition (h.joint i a)
  exact ⟨{ D := D
           df := e
           dd := s
           dn := n
           T := T
           U := fun i a => (hu i a).some
           represents := fun x i j => ht i (F.mark x i) ⟨x, rfl⟩ j }⟩

end Tests
end SectorWords
end
end Holant.Residual

import Holant.FactorDensity
import Holant.ResidualControl

/-!
# From a trace-rank bound for actual families to controls on cones

The blocks can be rectangular cuts in an ambient wire. Products are
formed after taking the cuts. The two labels are independent, with
identification imposed only in the normalizing sum.
-/

open Matrix
noncomputable section
namespace Holant
open Replica

variable {A B D I K α : Type} {V : α → Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {b : Bundle B} {d : Bundle D}

def readLabel [Fintype A] (J : Matrix A B ℂ) (F : A → Sq D) (i : B) : Sq D :=
  ∑ t, J t i • F t

theorem Replica.ConeFamily.read [Fintype A] {J : Matrix A B ℂ} {F : A → Sq D}
    (h : ConeFamily k Γ a.dual d F) (e : ConeMap k Γ a b J) :
    ConeFamily k Γ b.dual d (readLabel J F) := by
  have ht := e.transpose
  unfold ConeMap at ht
  unfold ConeFamily at *
  apply (ht.join (i := a.dual) h).same
  rintro ⟨i,u,v⟩
  simp [readLabel,Matrix.sum_apply]

theorem Replica.ConeFamily.keep {Δ : Menu} {F : A → Sq D}
    (h : ConeFamily k Γ a d F) (e : Extends k Γ Δ) : ConeFamily k Δ a d F := InCone.keep h e

def labelCells (F : A → Sq D) (i : A × D × D) : ℂ := F i.1 i.2.1 i.2.2

theorem Replica.ConeFamily.drawings {F : A → Sq D} (h : ConeFamily k Γ a d F) :
    F ∈ zClosure labelCells (insert 0 {T | Measurement.Exposed k Γ a d T}) := by
  let G (x : A × D × D → ℂ) := fun i => of fun j l => x (i,j,l)
  have he : G (labelCells F) = F := rfl
  rw [← he]
  apply zClosure_map (F := G) (fun i => PolyFn.var id i) (InCone.drawings h)
  rintro _ (rfl|hx)
  · exact mem_zClosure (Or.inl rfl)
  exact mem_zClosure (Or.inr hx)

namespace Reversed
open Residual

structure Cuts (D : Type) {α : Type} (V : α → Type) where
  E : ∀ a, Matrix D (V a) ℂ
  R : ∀ a, Matrix (V a) D ℂ

variable [Fintype D] [∀ a, Fintype (V a)]

def Cuts.block (c : Cuts D V) (M : Sq D) (a : α) : Sq (V a) := c.R a * M * c.E a

def Cuts.pairs (c : Cuts D V) (F G : B → Sq D) (ij : B × B) : Blocks V :=
  fun a => c.block (F ij.1) a * c.block (G ij.2) a

def same (i : B) : B × B := (i,i)

variable {c : Cuts D V} {U : Type} {u : U → K → ℂ}

theorem poly_pairs (c : Cuts D V) {F G : U → B → Sq D}
    (h : ∀ i, PolyMatrix u (fun t => F t i)) (g : ∀ i, PolyMatrix u (fun t => G t i)) :
    ∀ p, PolyFn u (fun t => familyEntries (c.pairs (F t) (G t)) p) := by
  rintro ⟨⟨i,j⟩,a,r,s⟩
  exact (((PolyMatrix.const u (c.R a)).mul (h i)).mul (.const _ (c.E a))).mul
    (((PolyMatrix.const u (c.R a)).mul (g j)).mul (.const _ (c.E a))) r s

variable [Fintype α] [∀ a, DecidableEq (V a)] [∀ a, Nonempty (V a)]

theorem controls_map {x : U} {S : Set U} {F : U → I → Blocks V} [Fintype B] {σ : B → I}
    (h : ∀ p, PolyFn u (fun t => familyEntries (F t) p)) (hx : x ∈ Holant.zClosure u S)
    (hs : ∀ t ∈ S, Controls σ (F t)) : Controls σ (F x) := by
  apply controls_of_closure (S := F '' S)
  · rintro _ ⟨y,hy,rfl⟩; exact hs y hy
  exact zClosure_iff.mp (zClosure_map (F := F) h hx
    (fun t ht => mem_zClosure (Set.mem_image_of_mem _ ht)))

variable [DecidableEq α] [Fintype B]

def Bound (k : Subfield ℂ) (Γ : Menu) (d : Bundle D) (c : Cuts D V) (B : Type)
    [Fintype B] : Prop :=
  ∀ (Δ : Menu) (b : Bundle B) (F G : B → Sq D), Extends k Γ Δ → Alphabet k Δ b →
    Measurement.Exposed k Δ b d F → Measurement.Exposed k Δ b d G →
    FullSum same (c.pairs F G) →
    TraceRankBound (sectorAlgebra (normalize same (c.pairs F G)))

theorem Bound.cone {Δ : Menu} {F G : B → Sq D} (h : Bound k Γ d c B)
    (e : Extends k Γ Δ) (ha : Alphabet k Δ b)
    (hf : ConeFamily k Δ b d F) (hg : ConeFamily k Δ b d G) :
    Controls same (c.pairs F G) := by
  apply controls_map (F := fun T => c.pairs T G)
    (poly_pairs c (fun i j l => PolyFn.var labelCells (i,j,l)) (fun _ => .const _ _)) hf.drawings
  intro X hx
  apply controls_map (F := fun T => c.pairs X T)
    (poly_pairs c (fun _ => .const _ _) (fun i j l => PolyFn.var labelCells (i,j,l))) hg.drawings
  intro Y hy
  rcases hx with rfl|hx
  · intro hu a
    have hh := hu a
    simp [selectedSum,Cuts.pairs,Cuts.block] at hh
  rcases hy with rfl|hy
  · intro hu a
    have hh := hu a
    simp [selectedSum,Cuts.pairs,Cuts.block] at hh
  exact controls_of_rank (h Δ b X Y e ha hx hy)

end Reversed
end Holant

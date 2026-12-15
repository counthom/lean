import Holant.TargetControl

/-! # The two readings of a family of central projections -/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical Replica Residual

variable {A B D I Z : Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {b : Bundle B} {d : Bundle D} {z : Bundle Z}

structure MarginalRead (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (d : Bundle D) where
  map : Sq A →ₗ[ℂ] Sq D
  inj : Function.Injective map
  control : ∀ {I B : Type} [Fintype B] {i : Bundle I} {L : Matrix B I ℂ} {F : B → Sq A},
    Coded k Γ i L a F → Coded k Γ i L d (fun j => map (F j))

def MarginalRead.direct (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : MarginalRead k Γ a a where
  map := LinearMap.id
  inj := Function.injective_id
  control h := h

def MarginalRead.cross (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) :
    MarginalRead k Γ (ends a) (a ⊙ₕ a) where
  map := {
    toFun := realigned
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  inj := Measurement.realigned_injective
  control := by
    intro I B _ i L F h
    change SliceMap k Γ i.dual (ends a) (ends a) (readLabel L F) at h
    change SliceMap k Γ i.dual (a ⊙ₕ a) (a ⊙ₕ a) (readLabel L (fun j => realigned (F j)))
    have g := h.realign
    simp only [readLabel,realigned_sum,realigned_scale] at g ⊢
    exact g

namespace TransferChart

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Z]
  {R : Z → Sq (A × B)} (c : ∀ t, TransferChart (R t))

omit [Fintype A] [DecidableEq A] in
theorem partial_cone (s : StableCones k Γ) (e : CopyCone k Γ z)
    (h : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) R) (u : ∀ t, (R t).IsHermitian) :
    SliceMap k Γ z a a (fun t => partialLeft (R t)) := by
  simp_rw [fun t => partial_transfer (u t)]
  have g := ((h.transfer.adjoint e s).act_one).transpose
  rw [Bundle.dual_dual] at g
  exact g

theorem single_at (s : StableCones k Γ) (e : Alphabet k Γ z)
    (h : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) R) (u : ∀ t, (R t).IsHermitian)
    (hs : SquareTest k Γ a.dual)
    (t : Z) (ht : Subsingleton (c t).atoms.X) : SingleBlock (R t) := by
  have g := copies_of_alphabet e
  have v := partial_cone s g h u
  have p := v.support g (fun i => by
    rw [partial_transfer (u i),(c i).first]
    exact (extend_herm _ (c i).posA.isHermitian).transpose)
    (fun i => (c i).central_support (u i))
  have w := p.transpose
  simp_rw [fun i => (c i).central_sum,transpose_transpose] at w
  exact (c t).single hs (Slices.pin w e t) (Slices.pin (return_cone c s g h) e t) ht

end TransferChart

variable [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z]
  {I : Z → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  {P : ∀ t, I t → Sq A} {M : Z → Sq A}

theorem MarginalRead.coded_pieces (w : MarginalRead k Γ a d) (e : CopyCone k Γ z)
    (p : ∀ t, Pieces (P t))
    (h : SliceMap k Γ z (a ⊙ₕ a) (a ⊙ₕ a) (fun t => agreement (P t)))
    (g : SliceMap k Γ z a a M) :
    ∃ L : Matrix (Σ t, I t) (Library Z A) ℂ, LabelCode k Γ (z ⊙ₕ ends a) (SectorColumns.J P) L ∧
      Coded k Γ (z ⊙ₕ ends a) L d (fun i : Σ t, I t => w.map (P i.1 i.2 * M i.1)) := by
  obtain ⟨L,hL⟩ := SectorColumns.encoded P e h p
  refine ⟨L,hL,?_⟩
  have hy := SectorColumns.weighted (P := P) (M := M) e hL.proj g
  have hx := w.control (I := Library Z A) (B := Σ t, I t) (i := z ⊙ₕ ends a) (L := L)
    (F := fun i : Σ t, I t => P i.1 i.2 * M i.1) hy
  exact hx

end Holant

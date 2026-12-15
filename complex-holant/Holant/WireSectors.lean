import Holant.VertexMinimum
import Holant.WireAlternative

/-!
# Two coordinate systems on each physical residual wire

The physical sectors can be oblique. The common numerical boundary
has the same dimension and uses disjoint standard coordinate frames.
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Tower Reversed

variable {A : Type} [Fintype A] [DecidableEq A] {a : Bundle A}
    {k : Subfield ℂ} {Γ : Menu}

structure Sectors (A : Type) [Fintype A] [DecidableEq A] where
  I : Type
  [fi : Fintype I]
  [ne : Nonempty I]
  V : I → Type
  [fv : ∀ i, Fintype (V i)]
  [dv : ∀ i, DecidableEq (V i)]
  [nv : ∀ i, Nonempty (V i)]
  P : I → Sq A
  c : Cuts A V
  laws : CutBasis P c
  total : ∑ i, P i = 1

attribute [instance] Sectors.fi Sectors.ne Sectors.fv Sectors.dv Sectors.nv

structure ResidualData (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (s : Sectors A) : Prop where
  shown : Shown k Γ a s.P
  tests : ∀ {Δ}, Extends k Γ Δ →
    AllReversed k Δ a s.P ∧ AllReversed k Δ (a ⊙ₕ a) (double s.P)

theorem sector_data (h : ResidualWire k Γ a) : ∃ s : Sectors A, ResidualData k Γ a s := by
  obtain ⟨I,fi,n,P,hp,l,q,t,r⟩ := h
  have he (i : I) : IsIdempotentElem (P i) := by simpa [IsIdempotentElem] using l i i
  choose J R f e using fun i => split_projection (he i)
  have vn (i : I) : Nonempty (Fin (P i).rank) := by
    by_contra! h
    apply q i
    rw [← f i]
    ext u v
    simp [mul_apply]
  have hx : CutBasis P (⟨J,R⟩ : Cuts A (fun i => Fin (P i).rank)) :=
    ⟨e,f,fun i j h => by simpa [h] using l i j⟩
  exact ⟨⟨I,fun i => Fin (P i).rank,P,⟨J,R⟩,hx,t⟩,hp,r⟩

namespace Sectors
variable (s : Sectors A)

theorem card : Fintype.card (Σ i, s.V i) = Fintype.card A := by
  have e := congrArg Matrix.trace s.total
  have f (i : s.I) : (s.P i).trace = (Fintype.card (s.V i) : ℂ) := by
    rw [← s.laws.proj,trace_mul_comm,s.laws.retract,trace_one]
  rw [Fintype.card_sigma]
  simpa only [trace_sum,f,trace_one,← Nat.cast_sum,Nat.cast_inj] using e

def index := Fintype.equivOfCardEq s.card

def E (t : s.I) : Matrix A (s.V t) ℂ :=
  of fun r j => (1 : Sq A) r (s.index ⟨t,j⟩)

theorem overlap (i j : s.I) (u : s.V i) (v : s.V j) :
    ((s.E i)ᴴ * s.E j) u v = (1 : Sq A) (s.index ⟨i,u⟩) (s.index ⟨j,v⟩) := by
  by_cases e : i = j
  · subst j; simp [E,mul_apply,one_apply,eq_comm]
  simp [E,mul_apply,one_apply,e,Ne.symm e]

theorem frame (t : s.I) : Frame (s.E t) := by
  rw [frame_iff]
  ext u v
  simp [s.overlap,one_apply]

theorem disjoint {i j : s.I} (h : i ≠ j) : (s.E i)ᴴ * s.E j = 0 := by
  ext u v
  rw [overlap,Matrix.zero_apply,one_apply_ne]
  exact fun e => h (congrArg Sigma.fst (s.index.injective e))

theorem cover : ∑ i, s.E i * (s.E i)ᴴ = 1 := by
  ext u v
  let f (z : A) := (1 : Sq A) u z * star ((1 : Sq A) v z)
  have e := s.index.sum_comp f
  rw [Fintype.sum_sigma] at e
  simp only [Matrix.sum_apply,mul_apply,conjTranspose_apply,E,of_apply]
  exact e.trans (by simp [f,one_apply])

end Sectors
end Holant.Layout

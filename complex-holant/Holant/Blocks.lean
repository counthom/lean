import Holant.Mode

/-!
# Positive blocks and purifications

A block description is given in Schmidt frames. The first pair joins the two
physical wires. The two other pairs join each wire to an auxiliary wire. The
local frames are rectangular isometries, so unused dimensions are harmless.
The empty sector set represents the zero matrix.
-/

open Matrix
open scoped Kronecker ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B C I J : Type}

/-- Orthonormal columns. -/
def Frame [Fintype A] (E : Matrix A I ℂ) : Prop := Eᴴ * E = 1

theorem Frame.eq [Fintype A] [hdec : DecidableEq I] {E : Matrix A I ℂ}
    (h : Frame E) : Eᴴ * E = 1 := by
  obtain rfl : hdec = Classical.typeDecidableEq I := Subsingleton.elim _ _
  exact h

theorem Frame.card_le [Fintype A] [Fintype I] {E : Matrix A I ℂ} (h : Frame E) :
    Fintype.card I ≤ Fintype.card A := by
  calc Fintype.card I = (Eᴴ * E).rank := by rw [h.eq, rank_one]
       _ ≤ E.rank := rank_mul_le_right ..
       _ ≤ _ := rank_le_card_height E

theorem Frame.kron [Fintype A] [Fintype B] {E : Matrix A I ℂ} {F : Matrix B J ℂ}
    (h : Frame E) (k : Frame F) : Frame (E ⊗ₖ F) := by
  unfold Frame
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, h.eq, k.eq, one_kronecker_one]
  ext; simp [one_apply]

/-- Sector dimensions are independent. Each leg of every sector is nonempty. -/
structure Shape where
  X : Type
  S : X → Type
  U : X → Type
  V : X → Type
  [finX : Fintype X]
  [finS : ∀ x, Fintype (S x)]
  [finU : ∀ x, Fintype (U x)]
  [finV : ∀ x, Fintype (V x)]
  s₀ : ∀ x, S x
  u₀ : ∀ x, U x
  v₀ : ∀ x, V x

attribute [instance] Shape.finX Shape.finS Shape.finU Shape.finV

namespace Shape
variable (d : Shape)

abbrev left := Σ x, d.S x × d.U x
abbrev right := Σ x, d.S x × d.V x
abbrev aux := Σ x, d.U x × d.V x

def row (c : d.aux) (s : d.S c.1) : d.left × d.right :=
  (⟨c.1,s,c.2.1⟩, ⟨c.1,s,c.2.2⟩)

/-- Select one of the Schmidt coordinates in each column. -/
def pick (c : d.aux) : d.left × d.right := d.row c (d.s₀ c.1)

theorem row_inj {c e : d.aux} {s : d.S c.1} {t : d.S e.1}
    (h : d.row c s = d.row e t) : c = e := by
  rcases c with ⟨x,u,v⟩
  rcases e with ⟨y,w,z⟩
  obtain rfl : x = y := congrArg (fun p => p.1.1) h
  simp [row] at h
  simp [h]

theorem pick_injective : Function.Injective d.pick := fun _ _ h => d.row_inj h

theorem one_sector (hc : Fintype.card (d.left × d.right) ≤ Fintype.card d.aux) :
    Subsingleton d.X ∧ ∀ x, Subsingleton (d.S x) := by
  have hs : Function.Surjective d.pick := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨d.pick_injective, le_antisymm (Fintype.card_le_of_injective _ d.pick_injective) hc⟩).2
  constructor
  · constructor
    intro x y
    obtain ⟨c,hc⟩ := hs (⟨x,d.s₀ x,d.u₀ x⟩, ⟨y,d.s₀ y,d.v₀ y⟩)
    exact (congrArg (fun p => p.1.1) hc).symm.trans (congrArg (fun p => p.2.1) hc)
  · intro x
    constructor
    intro s t
    obtain ⟨⟨y,u,v⟩,hy⟩ := hs (⟨x,s,d.u₀ x⟩, ⟨x,t,d.v₀ x⟩)
    obtain rfl : y = x := congrArg (fun p => p.1.1) hy
    simp [pick, row] at hy
    exact hy.1.1.symm.trans hy.2.1

end Shape

variable [Fintype A] [Fintype B]

/-- Nonzero coefficients may include phases, absorbed in the three local frames.
The reduced positive weights are their squared moduli. -/
structure PairData (A B : Type) [Fintype A] [Fintype B] where
  d : Shape
  L : Matrix A d.left ℂ
  R : Matrix B d.right ℂ
  left_frame : Frame L
  right_frame : Frame R
  p : ∀ x, d.S x → ℂ
  q : ∀ x, d.U x → ℂ
  r : ∀ x, d.V x → ℂ
  hp : ∀ x s, p x s ≠ 0
  hq : ∀ x u, q x u ≠ 0
  hr : ∀ x v, r x v ≠ 0

namespace PairData
variable (D : PairData A B)

def coeff (c : D.d.aux) (s : D.d.S c.1) :=
  D.p c.1 s * D.q c.1 c.2.1 * D.r c.1 c.2.2

theorem coeff_ne_zero (c : D.d.aux) (s : D.d.S c.1) : D.coeff c s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (D.hp _ _) (D.hq _ _)) (D.hr _ _)

/-- The three pairs before the orthogonal changes of physical coordinates. -/
def core : Matrix (D.d.left × D.d.right) D.d.aux ℂ :=
  Matrix.of fun i c => ∑ s, if i = D.d.row c s then D.coeff c s else 0

def mat : Matrix (A × B) D.d.aux ℂ := (D.L ⊗ₖ D.R) * D.core

/-- The gate obtained by discarding the third wire. -/
def gate : Sq (A × B) := D.mat * D.matᴴ

theorem mat_apply (a : A) (b : B) (x : D.d.X) (u : D.d.U x) (v : D.d.V x) :
    D.mat (a,b) ⟨x,u,v⟩ =
      ∑ s, D.L a ⟨x,s,u⟩ * D.R b ⟨x,s,v⟩ * (D.p x s * D.q x u * D.r x v) := by
  simp only [mat, mul_apply, core, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (D.d.row ⟨x,u,v⟩ s)]
  · simp [Shape.row, coeff]
  · intro j _ hj
    simp [hj]
  · simp

theorem core_pick (c e : D.d.aux) :
    D.core (D.d.pick c) e = if c = e then D.coeff c (D.d.s₀ c.1) else 0 := by
  by_cases h : c = e
  · subst e
    rcases c with ⟨x,u,v⟩
    simp [core, Shape.pick, Shape.row]
  · have hn (s : D.d.S e.1) : D.d.pick c ≠ D.d.row e s := fun he => h (D.d.row_inj he)
    simp [core, h, hn]

theorem has_left_inverse : ∃ T : Matrix D.d.aux (A × B) ℂ, T * D.mat = 1 := by
  let Z := diagonal (fun c : D.d.aux => (D.coeff c (D.d.s₀ c.1))⁻¹) *
    (1 : Sq (D.d.left × D.d.right)).submatrix D.d.pick id
  refine ⟨Z * (D.L ⊗ₖ D.R)ᴴ, ?_⟩
  rw [mat, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ D.core, (D.left_frame.kron D.right_frame).eq,
    Matrix.one_mul]
  unfold Z
  rw [Matrix.mul_assoc]
  have he : (1 : Sq (D.d.left × D.d.right)).submatrix D.d.pick id * D.core = D.core.submatrix D.d.pick id := by
    ext; simp [mul_apply, one_apply]
  rw [he]
  ext c e
  rw [diagonal_mul, submatrix_apply, id_eq, D.core_pick, one_apply]
  split <;> simp [D.coeff_ne_zero]

theorem gate_psd : D.gate.PosSemidef := posSemidef_self_mul_conjTranspose _

theorem single_of_full (hr : D.gate.rank = Fintype.card (A × B)) :
    Subsingleton D.d.X ∧ ∀ x, Subsingleton (D.d.S x) := by
  apply D.d.one_sector
  calc Fintype.card (D.d.left × D.d.right) ≤ Fintype.card (A × B) :=
          (D.left_frame.kron D.right_frame).card_le
       _ = D.gate.rank := hr.symm
       _ ≤ D.mat.rank := rank_mul_le_left ..
       _ ≤ _ := rank_le_card_width D.mat

/-- In a single sector with trivial shared factor, the two unshared factors
can have arbitrary dimensions, weights and local frames. -/
theorem factors_of_single (x : D.d.X) [Subsingleton D.d.X] [Subsingleton (D.d.S x)] :
    Factors (A := A) (B := B) (R := ℂ) D.gate := by
  let s := D.d.s₀ x
  let E : Matrix A (D.d.U x) ℂ :=
    Matrix.of fun a u => D.L a ⟨x,s,u⟩ * D.p x s * D.q x u
  let F : Matrix B (D.d.V x) ℂ :=
    Matrix.of fun b v => D.R b ⟨x,s,v⟩ * D.r x v
  refine ⟨E * Eᴴ, F * Fᴴ, ?_⟩
  intro a b i j
  have h (a : A) (b : B) (u : D.d.U x) (v : D.d.V x) :
      D.mat (a,b) ⟨x,u,v⟩ = E a u * F b v := by
    rw [mat_apply, Fintype.sum_eq_single s]
    · simp [E,F,s]; ring
    · exact fun t ht => (ht (Subsingleton.elim ..)).elim
  rw [gate, mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single x]
  · simp only [Fintype.sum_prod_type, conjTranspose_apply, h, mul_apply, Finset.sum_mul,
      Finset.mul_sum, star_mul]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  · exact fun t ht => (ht (Subsingleton.elim ..)).elim

theorem factors_of_full [Nonempty A] [Nonempty B]
    (hr : D.gate.rank = Fintype.card (A × B)) :
    Factors (A := A) (B := B) (R := ℂ) D.gate := by
  obtain ⟨hs,ht⟩ := D.single_of_full hr
  have hcard : Fintype.card (A × B) ≤ Fintype.card D.d.aux :=
    hr ▸ (rank_mul_le_left D.mat D.matᴴ).trans (rank_le_card_width D.mat)
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hcard)
  exact D.factors_of_single c.1

end PairData

/-- The positive block form, with zero permitted. -/
def BlockForm (H : Sq (A × B)) : Prop := ∃ D : PairData A B, H = D.gate

theorem BlockForm.psd {H : Sq (A × B)} (h : BlockForm H) : H.PosSemidef := by
  obtain ⟨D,rfl⟩ := h
  exact D.gate_psd

theorem BlockForm.factors [Nonempty A] [Nonempty B] {H : Sq (A × B)}
    (h : BlockForm H) (hH : H.PosDef) : Factors (A := A) (B := B) (R := ℂ) H := by
  obtain ⟨D,rfl⟩ := h
  exact D.factors_of_full (rank_of_isUnit _ hH.isUnit)

section Purification
variable [Fintype I] [DecidableEq I] [Fintype C]

/-- Purification on the support. A left inverse of the reference factor
is enough. No extension of an isometry to the ambient space is needed. -/
theorem purification {M : Matrix A I ℂ} {F : Matrix A C ℂ}
    (hleft : ∃ T : Matrix I A ℂ, T * M = 1) :
    F * Fᴴ = M * Mᴴ ↔ ∃ V : Matrix C I ℂ, Frame V ∧ F = M * Vᴴ := by
  constructor
  · intro h
    obtain ⟨T, ht⟩ := hleft
    have hc : Mᴴ * Tᴴ = 1 := by rw [← conjTranspose_mul, ht, conjTranspose_one]
    refine ⟨(T * F)ᴴ, ?_, ?_⟩
    · unfold Frame
      rw [conjTranspose_conjTranspose, conjTranspose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc T F, h, ← Matrix.mul_assoc, ht, Matrix.one_mul, hc]
      ext; simp [one_apply]
    · rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc]
      have he : (1 - M * T) * M = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ht, Matrix.mul_one, sub_self]
      have hz : (1 - M * T) * F = 0 := by
        apply trace_mul_conjTranspose_self_eq_zero_iff.mp
        rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ F, h, ← Matrix.mul_assoc,
            he, Matrix.zero_mul, Matrix.zero_mul, trace_zero]
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hz
      exact hz
  · rintro ⟨V,hV,rfl⟩
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, Matrix.mul_assoc M,
      hV.eq, Matrix.mul_one]

/-- A three-pair tensor in orthogonal sector frames, flattened against C.
This definition exhibits all three isometries, including the purifying one. -/
def Triangle (F : Matrix (A × B) C ℂ) : Prop :=
  ∃ (D : PairData A B) (V : Matrix C D.d.aux ℂ), Frame V ∧ F = D.mat * Vᴴ

/-- The two formulations agree for arbitrary rectangular flattenings. -/
theorem triangle_iff_blocks (F : Matrix (A × B) C ℂ) :
    Triangle F ↔ BlockForm (F * Fᴴ) := by
  unfold Triangle BlockForm PairData.gate
  exact exists_congr fun D => (purification D.has_left_inverse).symm

end Purification
end Holant

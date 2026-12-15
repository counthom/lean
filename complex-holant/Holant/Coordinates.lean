import Holant.SectorAtoms
import Holant.Frames

/-!
# Simultaneous frames and the three weights

Choose eigenframes on one minimal projection in each representation.
Transport them using paired partial isometries. In the new coordinates
both weights have the same shared diagonal factor.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I]
  {F : I → Matrix B A ℂ} {P p t r : Sq A} {Q q u : Sq B}

omit [Fintype I] in
theorem Bridge.transport [Fintype J] (h : Bridge F p r t) {E : Matrix A J ℂ}
    (hE : Frame E) (he : E * Eᴴ = r) :
    Frame (t * E) ∧ t * E * (t * E)ᴴ = p := by
  constructor
  · unfold Frame
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc tᴴ, h.initial, ← he,
      hE.left]
    exact hE
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc t E, he, h.right, h.final]

omit [Fintype I] in
theorem Bridge.transport_unit [Fintype J] {T : Sq A} (h : Bridge F p r t)
    {E : Matrix A J ℂ} (he : E * Eᴴ = r) : t * E * (T * E)ᴴ = t * Tᴴ := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc t E, he, h.right]

theorem transport_eigen [Fintype J] {E : Matrix A J ℂ} {w : J → ℂ} {c : ℂ}
    (ht : P * t = c • (t * P)) (he : ∀ a i, (P * E) a i = E a i * w i) :
    ∀ a i, (P * (t * E)) a i = (t * E) a i * (c * w i) := by
  intro a i
  rw [← Matrix.mul_assoc, ht, Matrix.smul_mul, Matrix.mul_assoc, Matrix.smul_apply,
    smul_eq_mul, mul_apply, mul_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [he]; ring

variable [DecidableEq A] [DecidableEq B]

structure Coordinates (d : SectorAtoms F P Q) where
  U : d.X → Type
  V : d.X → Type
  [finU : ∀ x, Fintype (U x)]
  [finV : ∀ x, Fintype (V x)]
  [neU : ∀ x, Nonempty (U x)]
  [neV : ∀ x, Nonempty (V x)]
  left : ∀ x, d.S x → Matrix A (U x) ℂ
  right : ∀ x, d.S x → Matrix B (V x) ℂ
  alpha : ∀ x, d.S x → ℂ
  tau : ∀ x, U x → ℂ
  sigma : ∀ x, V x → ℂ
  alpha_pos : ∀ x i, 0 < alpha x i
  tau_pos : ∀ x i, 0 < tau x i
  sigma_pos : ∀ x i, 0 < sigma x i
  frameL : ∀ x i, Frame (left x i)
  frameR : ∀ x i, Frame (right x i)
  lproj : ∀ x i, left x i * (left x i)ᴴ = d.p x i
  rproj : ∀ x i, right x i * (right x i)ᴴ = d.q x i
  eigenL : ∀ x i a j, (P * left x i) a j = left x i a j * (alpha x i * tau x j)
  eigenR : ∀ x i a j, (Q * right x i) a j = right x i a j * (alpha x i * sigma x j)
  units : ∀ x i j, Paired F (left x i * (left x j)ᴴ) (right x i * (right x j)ᴴ)

attribute [instance] Coordinates.finU Coordinates.finV Coordinates.neU Coordinates.neV

theorem SectorAtoms.coordinates (d : SectorAtoms F P Q) : Nonempty (Coordinates d) := by
  choose U uf un E τ hE he ht eE using fun x =>
    (d.atom x (d.s₀ x)).proj.eigenframe (d.atom _ _).ne d.balanced.left (d.atom _ _).comm
  choose V vf vn D σ hD hd hs eD using fun x =>
    (d.proj_q x (d.s₀ x)).eigenframe (d.ne_q _ _) d.balanced.right (d.comm_q _ _)
  choose T W c hc hT hW hp eT eW using d.matching
  refine ⟨{ U := U, V := V, finU := uf, finV := vf, neU := un, neV := vn
            left := fun x i => T x i * E x
            right := fun x i => W x i * D x
            alpha := c, tau := τ, sigma := σ
            alpha_pos := hc, tau_pos := ht, sigma_pos := hs
            frameL := fun x i => ((hT x i).transport (hE x) (he x)).1
            frameR := fun x i => ((hW x i).transport (hD x) (hd x)).1
            lproj := fun x i => ((hT x i).transport (hE x) (he x)).2
            rproj := fun x i => ((hW x i).transport (hD x) (hd x)).2
            eigenL := fun x i => transport_eigen (eT x i) (eE x)
            eigenR := fun x i => transport_eigen (eW x i) (eD x)
            units := ?_ }⟩
  intro x i j
  rw [(hT x i).transport_unit (he x), (hW x i).transport_unit (hd x)]
  exact (hp x i).mul (hp x j).adj

namespace Coordinates
variable {d : SectorAtoms F P Q} (c : Coordinates d)

def shape : Shape where
  X := d.X
  S := d.S
  U := c.U
  V := c.V
  s₀ := d.s₀
  u₀ _ := Classical.arbitrary _
  v₀ _ := Classical.arbitrary _

theorem orthL (x y) (i : d.S x) (j : d.S y) (hne : (⟨x,i⟩ : Sigma d.S) ≠ ⟨y,j⟩) :
    (c.left x i)ᴴ * c.left y j = 0 :=
  (c.frameL _ _).orth (c.frameL _ _) (by rw [c.lproj,c.lproj,d.orth _ _ _ _ hne])

theorem orthR (x y) (i : d.S x) (j : d.S y) (hne : (⟨x,i⟩ : Sigma d.S) ≠ ⟨y,j⟩) :
    (c.right x i)ᴴ * c.right y j = 0 :=
  (c.frameR _ _).orth (c.frameR _ _) (by rw [c.rproj,c.rproj,d.orth_q _ _ _ _ hne])

theorem eigen_left (x i) :
    P * c.left x i = c.alpha x i • (c.left x i * diagonal (c.tau x)) := by
  ext a j
  rw [c.eigenL,Matrix.smul_apply,smul_eq_mul,mul_diagonal]
  ring

theorem eigen_right (x i) :
    Q * c.right x i = c.alpha x i • (c.right x i * diagonal (c.sigma x)) := by
  ext a j
  rw [c.eigenR,Matrix.smul_apply,smul_eq_mul,mul_diagonal]
  ring

theorem unit_bridge (x i j) :
    Bridge F (d.p x i) (d.p x j) (c.left x i * (c.left x j)ᴴ) := by
  refine ⟨⟨_,c.units _ _ _⟩, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc (c.left x i), (c.frameL _ _).eq, Matrix.mul_one, c.lproj]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (c.left x i)ᴴ, (c.frameL _ _).eq, Matrix.one_mul, c.lproj]
  · rw [← c.lproj, ← Matrix.mul_assoc, (c.frameL _ _).left]
  · rw [← c.lproj, Matrix.mul_assoc, (c.frameL _ _).right]

theorem corner (x i j) {Z : Sq A} (hz : Linked F Z) :
    ∃ z : ℂ, d.p x i * Z * d.p x j = z • (c.left x i * (c.left x j)ᴴ) := by
  apply (c.unit_bridge x i j).scalar d.balanced (d.atom _ _)
  · exact ((d.atom _ _).linked.mul hz).mul (d.atom _ _).linked
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.atom _ _).proj.idem]
  · rw [Matrix.mul_assoc, (d.atom _ _).proj.idem]

end Coordinates
end Holant

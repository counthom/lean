import Holant.Private
import Holant.Labels

/-!
# Elimination of decaying modes on equal sectors

The only obstruction used is (Q). In particular, exposing the individual
shared strands or unconditional exchange on them is unnecessary.
-/
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I S U : Type} [Fintype A] [Fintype B] [Fintype I]

def columns (E : S → Matrix A U ℂ) : Matrix A (S × U) ℂ :=
  Matrix.of fun a r => E r.1 a r.2

theorem columns_entry (E : S → Matrix A U ℂ) (M : Sq A) (i j : S) (u v : U) :
    restrictGate (columns E) M (i,u) (j,v) = ((E i)ᴴ * M * E j) u v := rfl

omit [Fintype A] in
theorem columns_single [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U]
    (E : S → Matrix A U ℂ) (i j : S) (u v : U) :
    columns E * single (i,u) (j,v) (1:ℂ) * (columns E)ᴴ = E i * single u v (1:ℂ) * (E j)ᴴ := by
  ext a b
  simp [mul_apply,columns,single_apply,ite_and]

variable [DecidableEq A] [DecidableEq B] {F : I → Matrix B A ℂ} {P : Sq A} {Q : Sq B}
  {d : SectorAtoms F P Q}

namespace Coordinates

variable (c : Coordinates d)

abbrev J (x) := columns (c.left x)

theorem frameJ (x) : Frame (c.J x) := by
  unfold Frame
  ext ⟨i,u⟩ ⟨j,v⟩
  change ((c.left x i)ᴴ * c.left x j) u v = _
  by_cases h : i = j
  · subst j
    rw [(c.frameL _ _).eq]
    simp [one_apply]
  · rw [c.orthL _ _ _ _ (by simpa using h)]
    simp [one_apply,h]

theorem rangeJ (x) : c.J x * (c.J x)ᴴ = d.e x := by
  ext a b
  simp only [J,columns,SectorAtoms.e,← c.lproj, Matrix.sum_apply,mul_apply,
    Fintype.sum_prod_type,conjTranspose_apply,of_apply]

theorem compressed_entry (x i j k l) (Z : Sq (c.U x)) :
    (c.left x i)ᴴ * (c.left x k * Z * (c.left x l)ᴴ) * c.left x j =
      if i = k ∧ j = l then Z else 0 := by
  by_cases hi : i = k
  · subst k
    by_cases hj : j = l
    · subst l
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(c.frameL _ _).eq,Matrix.one_mul,
        Matrix.mul_assoc,(c.frameL _ _).eq,Matrix.mul_one]
      simp
    · simp only [Matrix.mul_assoc,c.orthL x x l j (by simpa using Ne.symm hj),Matrix.mul_zero]
      simp [hj]
  · simp only [← Matrix.mul_assoc,c.orthL x x i k (by simpa using hi),Matrix.zero_mul]
    simp [hi]

theorem compressed_pow (x) (n : ℕ) :
    restrictGate (sandwich (c.J x)) (gramOp F ^ n) = lifted (d.S x) (c.localOp x ^ n) := by
  ext ⟨⟨i,u⟩,⟨j,v⟩⟩ ⟨⟨k,w⟩,⟨l,z⟩⟩
  rw [← act_entry (restrictGate (sandwich (c.J x)) (gramOp F ^ n)) (i,u) (j,v) (k,w) (l,z),restrict_sandwich,columns_single]
  change restrictGate (columns (c.left x))
      (act _ _) (i,u) (j,v) = _
  rw [columns_entry,c.transport_pow,c.compressed_entry]
  simp only [lifted,of_apply,liftBlock]
  split
  · exact act_entry ..
  · rfl

theorem same_square (x) (n : ℕ) :
    restrictGate (c.J x ⊗ₖ c.J x) (realigned (gramOp F ^ n)) ^ 2 =
      exchanged (d.S x) (c.localOp x ^ n) ^ 2 := by
  rw [restrict_realigned,c.compressed_pow,square_lifted]

theorem local_eq {k : Subfield ℂ} [IsAlgClosed k] {Γ : Menu} {a : Bundle A}
    (hg : Γ.over k) (hq : NoQ k Γ) (h : Has k Γ (ends a) (gramOp F))
    (x : d.X) (hp : Has k Γ a (d.e x)) :
    c.localOp x = line (c.D x) ((c.z x)⁻¹ • c.D x) := by
  have : Nonempty (d.S x) := ⟨d.s₀ x⟩
  by_contra hn
  obtain ⟨n,hpos,hd,hf⟩ := finite_witness (d.s₀ x) (c.local_herm x) (c.local_star x)
    (c.D_pos x) ((c.D_pos x).smul (inv_pos.mpr (c.z_pos x))) (c.local_limit x) hn
  exact hf (hq.testSquare hg (c.frameJ x) (by rwa [c.rangeJ]) (h.pow hpos).realign hd
    (c.same_square x n))

theorem diagonal_fixed (x : d.X) (he : c.localOp x = line (c.D x) ((c.z x)⁻¹ • c.D x))
    (Z : Sq A) (i j : d.S x) :
    act (gramOp F ^ 2) (d.p x i * Z * d.p x j) =
      act (gramOp F) (d.p x i * Z * d.p x j) := by
  have hi : c.localOp x ^ 2 = c.localOp x := by
    have hh := limit_idempotent (c.local_limit x)
    rw [sq,he,hh]
  have hw : d.p x i * Z * d.p x j =
      c.left x i * ((c.left x i)ᴴ * Z * c.left x j) * (c.left x j)ᴴ := by
    rw [← c.lproj,← c.lproj]
    simp only [Matrix.mul_assoc]
  rw [hw,c.transport_pow,c.transport,hi]

end Coordinates
end Holant

import Holant.Nonnegative
import Holant.Diagonal

/-!
# Distinct sectors cannot interact

A nonzero block of a self-adjoint return operator persists in every
positive power. The limiting projection, on the other hand, has only
equal sectors. A classical overlap test distinguishes these cases
without drawing the limiting values of any scalar table.
-/
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]

theorem OrthProj.kron {p : Sq A} {q : Sq B} (h : OrthProj p) (e : OrthProj q) :
    OrthProj (p ⊗ₖ q) :=
  ⟨by rw [IsHermitian,conjTranspose_kronecker,h.herm.eq,e.herm.eq],
    by rw [← mul_kronecker_mul,h.idem,e.idem]⟩

theorem OrthProj.transpose {p : Sq A} (h : OrthProj p) : OrthProj pᵀ :=
  ⟨h.herm.transpose,by rw [← transpose_mul,h.idem]⟩

omit [Fintype J] in
theorem act_zone (p : J → Sq A) (x y : J) (Z : Sq A) :
    act (zone p x y) Z = p x * Z * p y := by
  rw [zone,act_kron,transpose_transpose]

theorem OrthProj.score {p : Sq A} (h : OrthProj p) (M : Sq A) :
    (p * (Mᴴ * M)).trace = ((M * p)ᴴ * (M * p)).trace := by
  conv_rhs => rw [conjTranspose_mul,h.herm.eq,← Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,h.idem,Matrix.mul_assoc]

omit [Fintype J] in
theorem reading_cont (p : J → Sq A) : Continuous (reading p) := by
  apply continuous_matrix
  intro i j
  change Continuous fun T : Sq (A × A) => (zone p i j * T).trace
  simp only [trace,diag_apply,mul_apply]
  fun_prop

def gramMinor (x y : J) (M : Sq J) : ℂ :=
  let H := Mᵀ * M
  H x x * H y y - H x y * H y x

theorem gramMinor_cts (x y : J) : Continuous (gramMinor x y) := by
  unfold gramMinor
  simp only [mul_apply,transpose_apply]
  fun_prop

theorem gramMinor_ne {M : Sq J} {x y : J} (h : x ≠ y)
    (hd : ∀ i j, i ≠ j → M i j = 0) (hn : ∀ i, M i i ≠ 0) : gramMinor x y M ≠ 0 := by
  have he (a b) : (Mᵀ * M) a b = M a a * M a b := by
    rw [mul_apply,Fintype.sum_eq_single a,transpose_apply]
    intro i hi
    rw [transpose_apply,hd i a hi,zero_mul]
  simp only [gramMinor,he,hd x y h,mul_zero,zero_mul,sub_zero]
  exact mul_ne_zero (mul_ne_zero (hn _) (hn _)) (mul_ne_zero (hn _) (hn _))

variable [DecidableEq A] [DecidableEq B] {F : I → Matrix B A ℂ} {P : Sq A} {Q : Sq B}
  {d : SectorAtoms F P Q}

namespace Coordinates

variable (c : Coordinates d)

theorem score_eq (T : Sq (A × A)) (x y : d.X) :
    reading d.e (Tᴴ * T) x y =
      ((T * zone d.e x y)ᴴ * (T * zone d.e x y)).trace :=
  ((d.e_proj x).kron (d.e_proj y).transpose).score T

theorem score_zero (T : Sq (A × A)) (x y : d.X) :
    reading d.e (Tᴴ * T) x y = 0 ↔ T * zone d.e x y = 0 := by
  rw [score_eq,trace_conjTranspose_mul_self_eq_zero_iff]

theorem zone_v (x i j) :
    act (zone d.e x x) (c.v x i j) = c.v x i j := by
  rw [act_zone,under_trans (d.ep _ _) (c.v_support x i j).1]
  have he := (d.e_proj x).reverse (d.atom x j).proj (d.ep x j)
  calc c.v x i j * d.e x = c.v x i j * d.p x j * d.e x := by rw [(c.v_support x i j).2]
       _ = _ := by rw [Matrix.mul_assoc,he,(c.v_support x i j).2]

theorem zone_v_zero (x y : d.X) (h : x ≠ y) (t i j) :
    act (zone d.e x y) (c.v t i j) = 0 := by
  have hx := c.zone_v t i j
  rw [act_zone] at hx
  calc act (zone d.e x y) (c.v t i j) =
       d.e x * (d.e t * c.v t i j * d.e t) * d.e y := by rw [act_zone,hx]
     _ = _ := by
       rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (d.e t) (d.e y)]
       by_cases e : x = t
       · subst t
         rw [d.e_mul x y,ite_eq_right h,Matrix.mul_zero]
       · rw [d.e_mul x t,ite_eq_right e,Matrix.zero_mul,Matrix.zero_mul]

theorem top_off (x y : d.X) (h : x ≠ y) : c.top * zone d.e x y = 0 := by
  have he : (zone d.e x y).IsHermitian := ((d.e_proj x).kron (d.e_proj y).transpose).herm
  have hz (V : Sq A) : outer V (0 : Sq A) = 0 := by simp [outer]
  simp only [top,Matrix.sum_mul,Matrix.smul_mul,outer_mul,he.eq,c.zone_v_zero x y h,hz,
    smul_zero,Finset.sum_const_zero]

theorem top_diag (x : d.X) : c.top * zone d.e x x ≠ 0 := by
  intro h
  let i := d.s₀ x
  have he := c.fixed_resolution (c.top_v x i i)
  have hz : act (c.top * zone d.e x x) (c.v x i i) = c.v x i i := by
    rw [act_mul,c.zone_v,he]
  have h0 (Y : Sq A) : act (0 : Sq (A × A)) Y = 0 := by apply flat_injective; simp
  rw [h,h0] at hz
  have hw := c.v_norm x i i
  rw [← hz,Matrix.mul_zero,trace_zero] at hw
  exact (c.z_pos x).ne hw

include c in
theorem off_zero {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} [Nonempty d.X] {n : ℕ}
    (hq : NoQ k Γ) (hl : Labels k Γ n a d.e) (h : Has k Γ (ends a) (gramOp F))
    (x y : d.X) (hxy : x ≠ y) : gramOp F * zone d.e x y = 0 := by
  let K := gramOp F
  let g (m : ℕ) := reading d.e ((K ^ (m+1))ᴴ * K ^ (m+1))
  let G := reading d.e (c.topᴴ * c.top)
  have ht : Tendsto (fun m : ℕ => K ^ (m+1)) atTop (𝓝 c.top) :=
    c.limit.1.comp (tendsto_add_atTop_nat 1)
  have hg : Tendsto g atTop (𝓝 G) :=
    (reading_cont _).continuousAt.tendsto.comp (ht.star.mul ht)
  have hd : ∀ i, G i i ≠ 0 := fun i => mt (score_zero _ _ _).mp (c.top_diag i)
  have ho : ∀ i j, i ≠ j → G i j = 0 :=
    fun i j he => (score_zero _ _ _).mpr (c.top_off i j he)
  have hu := ((gramMinor_cts x y).continuousAt.tendsto.comp hg).eventually
    (eventually_ne_nhds (gramMinor_ne hxy ho hd))
  have hv := (((continuous_id' (X := Sq d.X)).matrix_elem x x).continuousAt.tendsto.comp hg).eventually (eventually_ne_nhds (hd x))
  obtain ⟨m,hm,hu⟩ := (hv.and hu).exists
  have he : Has k Γ (ends a) (K ^ (m+1)) := h.pow_succ _
  have hw : ClassicalTable k Γ n (g m) :=
    hl.readClassical ((show Has k Γ (ends a) (K ^ (m+1))ᴴ from by
      rw [((gramOp_psd F).isHermitian.pow _).eq]; exact he).mul he)
  have hp (i j) : 0 ≤ g m i j := by
    unfold g
    rw [score_eq]
    exact (posSemidef_conjTranspose_mul_self _).trace_nonneg
  by_contra hb
  have hne : g m x y ≠ 0 := fun hz =>
    hb (kill_of_pow_kill (gramOp_psd F).isHermitian (m+1) ((score_zero _ _ _).mp hz))
  exact hu (sub_eq_zero.mpr (hl.overlap hq hw hp x x y hm hne))

end Coordinates
end Holant

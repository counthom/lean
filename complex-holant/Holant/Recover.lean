import Holant.Undo

/-! # Recovery of the positive two-wire form from an idempotent return -/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I X : Type} {S U V : X → Type}

def assemble (L : ∀ x, S x → Matrix A (U x) ℂ) : Matrix A (Σ x, S x × U x) ℂ :=
  Matrix.of fun a r => L r.1 r.2.1 a r.2.2

theorem frame_iff [Fintype A] [hdec : DecidableEq I] {M : Matrix A I ℂ} :
    Frame M ↔ Mᴴ * M = 1 := by
  obtain rfl : hdec = Classical.typeDecidableEq I := Subsingleton.elim _ _
  rfl

theorem assemble_frame [Fintype A] (L : ∀ x, S x → Matrix A (U x) ℂ)
    (hl : ∀ x i, Frame (L x i))
    (ho : ∀ x y i j, (⟨x,i⟩ : Sigma S) ≠ ⟨y,j⟩ → (L x i)ᴴ * L y j = 0) : Frame (assemble L) := by
  rw [frame_iff]
  ext ⟨x,i,u⟩ ⟨y,j,v⟩
  rw [one_apply]
  by_cases h : (⟨x,i⟩ : Sigma S) = ⟨y,j⟩
  · obtain rfl : x = y := (Sigma.mk.inj h).1
    obtain rfl : i = j := eq_of_heq (Sigma.mk.inj h).2
    change ((L x i)ᴴ * L x i) u v = _
    rw [(hl x i).eq, one_apply]
    simp
  · have hn : (⟨x,(i,u)⟩ : Σ x, S x × U x) ≠ ⟨y,(j,v)⟩ :=
      fun he => h (congrArg (fun z => (⟨z.1,z.2.1⟩ : Sigma S)) he)
    simp only [hn, ↓reduceIte]
    exact congrArg (fun M => M u v) (ho x y i j h)

theorem Frame.conjugate [Fintype A] {M : Matrix A I ℂ} (h : Frame M) : Frame (M.map star) := by
  change (M.map (starRingEnd ℂ))ᴴ * M.map (starRingEnd ℂ) = _
  rw [← conjTranspose_map (starRingEnd ℂ) (fun _ => rfl), ← Matrix.map_mul, h.eq]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem sum_pairs {J K : Type} [Fintype J] [Fintype K] (f g : J → K → ℂ) :
    (∑ p, (∑ i, f i p) * star (∑ j, g j p)) =
    ∑ i, ∑ j, ∑ p, f i p * star (g j p) := by
  simp only [star_sum, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem expand_squared [Fintype I] [DecidableEq I] (L R : Matrix A I ℂ) (d : I → ℂ) (i j : A) :
    (L * (diagonal d * diagonal d) * Rᴴ) i j =
      ∑ u, L i u * (d u * d u) * star (R j u) := by
  rw [diagonal_mul_diagonal, mul_apply]
  simp only [mul_diagonal, conjTranspose_apply]

theorem pair_weight {a b d e z : ℂ} (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hz : 0 < z) (u v r s : ℂ) :
    (star u * v * (a * d * (e / root z))) * star (star r * s * (b * d * (e / root z))) =
      z⁻¹ * (a * b * (v * (e * e) * star s * star (u * (d * d) * star r))) := by
  have hzi : z⁻¹ = (root z)⁻¹ * (root z)⁻¹ := by rw [← mul_inv, root_mul hz]
  simp only [star_mul,star_inv₀,star_star,star_root,conj_of_pos hb,conj_of_pos hd,
    conj_of_pos he,hzi,div_eq_mul_inv]
  ring

variable [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B]
  {F : I → Matrix B A ℂ} {P : Sq A} {Q : Sq B} {d : SectorAtoms F P Q}

namespace Coordinates
variable (c : Coordinates d)

/-- The first wire is conjugated because transfer was defined on its dual. -/
def pairs : PairData A B where
  d := c.shape
  L := (assemble c.left).map star
  R := assemble c.right
  left_frame := (assemble_frame c.left c.frameL c.orthL).conjugate
  right_frame := assemble_frame c.right c.frameR c.orthR
  p := c.alpha
  q := c.tau
  r x i := c.sigma x i / root (c.z x)
  hp x i := (c.alpha_pos x i).ne'
  hq x i := (c.tau_pos x i).ne'
  hr x i := div_ne_zero (c.sigma_pos x i).ne' (root_pos (c.z_pos x)).ne'

def part (a : A) (b : B) (x : d.X) (i : d.S x) (p : c.U x × c.V x) : ℂ :=
  star (c.left x i a p.1) * c.right x i b p.2 *
    (c.alpha x i * c.tau x p.1 * (c.sigma x p.2 / root (c.z x)))

theorem mat_entry (a b) (x : d.X) (u : c.U x) (v : c.V x) : c.pairs.mat (a,b) ⟨x,u,v⟩ = ∑ i, c.part a b x i (u,v) :=
  c.pairs.mat_apply _ _ _ _ _

theorem part_product (a a' b b' x i j) :
    ∑ p, c.part a b x i p * star (c.part a' b' x j p) =
      (c.z x)⁻¹ * (c.alpha x i * c.alpha x j *
       (c.w₂ x i j b b' * star (c.v₂ x i j a a'))) := by
  rw [Fintype.sum_prod_type, w₂, v₂, D, E, expand_squared, expand_squared, star_sum,
      mul_comm (∑ v, _), Fintype.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [mul_comm (star _)]
  exact pair_weight (c.alpha_pos x j) (c.tau_pos x u) (c.sigma_pos x v) (c.z_pos x)
    (c.left x i a u) (c.right x i b v) (c.left x j a' u) (c.right x j b' v)

theorem transfer_pairs : transfer c.pairs.gate =
    ∑ x, ∑ i, ∑ j, (c.z x)⁻¹ • ((c.alpha x i * c.alpha x j) •
      outer (c.w₂ x i j) (c.v₂ x i j)) := by
  ext ⟨b,b'⟩ ⟨a,a'⟩
  change (c.pairs.mat * c.pairs.matᴴ) (a,b) (a',b') = _
  rw [mul_apply, Fintype.sum_sigma]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outer, vecMulVec_apply,
    Pi.star_apply,flat,conjTranspose_apply]
  change (∑ x : d.X, ∑ p : c.U x × c.V x, c.pairs.mat (a,b) ⟨x,p⟩ * star (c.pairs.mat (a',b') ⟨x,p⟩)) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Eq.trans ?_ ((sum_pairs (c.part a b x) (c.part a' b' x)).trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => c.part_product a a' b b' x i j))
  exact Finset.sum_congr rfl fun ⟨u,v⟩ _ => congrArg₂ (fun x y : ℂ => x * star y)
    (c.mat_entry a b x u v) (c.mat_entry a' b' x u v)

theorem recovers {R : Sq (A × B)} (he : gramOp F = c.top)
    (hf : transfer R = sandwich (CFC.sqrt Q) * kraus F * sandwich (CFC.sqrt P)) :
    BlockForm R := by
  refine ⟨c.pairs, transfer_injective ?_⟩
  rw [hf, c.unnormalized he, c.transfer_pairs]

end Coordinates

open Filter Topology

/-- An idempotent transfer Gram operator already forces the full block form.
All the intermediate choices of sector bases have been discharged. -/
theorem balanced_recovery {R : Sq (A × B)} (h : Balanced F P Q)
    (he : gramOp F * gramOp F = gramOp F)
    (hf : transfer R = sandwich (CFC.sqrt Q) * kraus F * sandwich (CFC.sqrt P)) :
    BlockForm R := by
  obtain ⟨d⟩ := h.group_atoms
  obtain ⟨c⟩ := d.coordinates
  refine c.recovers ?_ hf
  apply tendsto_nhds_unique _ c.limit.1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_succ]
  exact (pow_mul_of_fixed he m).symm

/-- The gate itself, with no choice of Kraus expansion among the hypotheses. -/
theorem blockForm_of_idempotent {R : Sq (A × B)} (hr : R.PosSemidef)
    (ha : (act (transfer R)ᴴ 1).PosDef) (hb : (act (transfer R) 1).PosDef)
    (he : let K := gramOp (normalized (slices (CFC.sqrt R))); K * K = K) :
    BlockForm R := by
  rw [(margins_of_transfer hr).1] at ha
  rw [(margins_of_transfer hr).2] at hb
  apply balanced_recovery (normalized_balanced ha hb) he
  rw [transfer_pos hr]
  exact (undo_normalization ha hb).symm

end Holant

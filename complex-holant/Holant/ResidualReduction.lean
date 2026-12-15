import Holant.ResidualIntegralPairs
import Holant.ResidualSpecializedPaths

/-!
# Projective comparison and lap traces across reduction

A scalar relating two integral matrices with integral inverse is a
unit. Apply this to path products after rebasing at states, including
the scalar normalization of every transition. Coherence passes to
the residue field and then through a geometric specialization.
-/

namespace Holant.Residual
open Matrix Classical IsLocalRing
noncomputable section

variable {K S E D : Type} [Field K] [Fintype D] [DecidableEq D]
  {O : ValuationSubring K} {src dst : E → S} {es fs : List E}

namespace Cover

theorem scalar_unit [Nonempty D] {M N : (Matrix D D O)ˣ} {c : K}
    (h : O.subtype.mapMatrix M.val = c • O.subtype.mapMatrix N.val) :
    ∃ a : O, (a : K) = c ∧ IsUnit a ∧ M.val = a • N.val := by
  obtain ⟨i⟩ := ‹Nonempty D›
  let a := (M.val * N.inv) i i
  have hh : O.subtype.mapMatrix (M.val * N.inv) = c • (1 : Matrix D D K) := by
    rw [map_mul, h, Matrix.smul_mul, ← map_mul, N.val_inv, map_one]
  have ha : (a : K) = c := by
    have he := congrArg (fun A => A i i) hh
    simpa [RingHom.mapMatrix_apply,a] using he
  have he : M.val = a • N.val := by
    refine Matrix.ext fun j k => Subtype.ext ?_
    have he := congrArg (fun A => A j k) h
    simpa [RingHom.mapMatrix_apply,ha] using he
  have hr : (residue O).mapMatrix M.val = residue O a • (residue O).mapMatrix N.val := by
    rw [he]
    ext
    simp [RingHom.mapMatrix_apply]
  refine ⟨a,ha,(residue_ne_zero_iff_isUnit _).mp ?_,he⟩
  intro hz
  rw [hz,zero_smul] at hr
  exact (Units.map (RingHom.mapMatrix (m := D) (residue O)).toMonoidHom M).ne_zero hr

theorem project [Nonempty D] {M N : (Matrix D D O)ˣ} {c : K}
    (h : O.subtype.mapMatrix M.val = c • O.subtype.mapMatrix N.val) :
    ∃ a : ResidueField O, a ≠ 0 ∧
      (residue O).mapMatrix M.val = a • (residue O).mapMatrix N.val := by
  obtain ⟨a,_,hu,he⟩ := scalar_unit h
  refine ⟨_,(residue_ne_zero_iff_isUnit _).mpr hu,?_⟩
  rw [he]
  ext
  simp [RingHom.mapMatrix_apply]

theorem read_matrix {R L : Type} [CommRing R] [Field L] (φ : R →+* L)
    (U : E → (Matrix D D R)ˣ) (l : List E) :
    φ.mapMatrix (read U l).val = motion (fun e => φ.mapMatrix (U e).val) l := by
  induction l with
  | nil => exact map_one _
  | cons e l ih => rw [motion, read, Units.val_mul, map_mul, ih]

end Cover

variable {M : E → Matrix D D K}

theorem Walk.rebase {s t : S} (p : Walk src dst s t es)
    (B : S → Matrix D D K) (hu : ∀ s, IsUnit (B s)) (M : E → Matrix D D K) :
    motion (fun e => (B (dst e))⁻¹ * M e * B (src e)) es =
      (B t)⁻¹ * motion M es * B s := by
  induction p with
  | nil s => rw [motion, motion, Matrix.mul_one,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hu _))]
  | cons e _ ih =>
    rw [motion, motion, ih, Matrix.mul_assoc _ (B (dst e)), ← Matrix.mul_assoc (B (dst e)),
      ← Matrix.mul_assoc (B (dst e)), mul_nonsing_inv _
        ((isUnit_iff_isUnit_det _).mp (hu _)), Matrix.one_mul]
    simp only [Matrix.mul_assoc]

theorem Coherent.rebase (h : Coherent src dst M)
    (B : S → Matrix D D K) (hu : ∀ s, IsUnit (B s)) :
    Coherent src dst (fun e => (B (dst e))⁻¹ * M e * B (src e)) := by
  intro s t es fs p q hl
  obtain ⟨c,hc⟩ := h p q hl
  exact ⟨c,by rw [p.rebase B hu, q.rebase B hu, hc, Matrix.mul_smul, Matrix.smul_mul]⟩

theorem Coherent.reduce [Nonempty D] {U : E → (Matrix D D O)ˣ}
    (h : Coherent src dst (fun e => O.subtype.mapMatrix (U e).val)) :
    Coherent src dst (fun e => (residue O).mapMatrix (U e).val) := by
  intro s t es fs p q hl
  obtain ⟨c,hc⟩ := h p q hl
  rw [← Cover.read_matrix, ← Cover.read_matrix] at hc ⊢
  obtain ⟨a,_,hh⟩ := Cover.project hc
  exact ⟨a,hh⟩

namespace Chain.System.AlgebraicFrames
open Scaling.Words.Network
variable {X : Type} {d : System S E X} {O : ValuationSubring ℂ}
  (F : d.AlgebraicFrames O)

def atSize (r : ℕ) (s : S) : Sq (Fin r) :=
  if h : d.dim s = r then (F.B s).submatrix (d.index h) (d.index h) else 1

def factor (r : ℕ) (e : E) := if d.dim (d.src e) = r then F.c e else 1

theorem atSize_unit (r : ℕ) (s : S) : IsUnit (F.atSize r s) := by
  unfold atSize
  split
  · next h =>
    apply (isUnit_iff_isUnit_det _).mpr
    apply isUnit_det_of_left_inverse (B := (F.B s)⁻¹.submatrix (d.index h) (d.index h))
    rw [submatrix_mul_equiv, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (F.unit s)),
      submatrix_one_equiv]
  · exact isUnit_one

theorem factor_ne_zero (r : ℕ) (e : E) : F.factor r e ≠ 0 := by
  unfold factor
  split
  · exact (F.scalar e).1
  · exact one_ne_zero

namespace Table

variable {F} {hd : d.Local} (R : F.Table hd)

def operators (r : ℕ) (e : E) := resize (R.U e) r

theorem model (r : ℕ) (e : E) :
    O.subtype.mapMatrix (R.operators r e).val =
      (F.atSize r (d.dst e))⁻¹ * (F.factor r e • d.model r e) * F.atSize r (d.src e) := by
  by_cases hs : d.dim (d.src e) = r
  · subst r
    have ht := same_dim hd e
    rw [atSize, dite_eq_left ht, atSize, dite_eq_left rfl, System.model,
      dite_eq_left ⟨ht,rfl⟩, factor, ite_eq_left rfl, inv_submatrix_equiv, Matrix.mul_smul,
      Matrix.smul_mul, submatrix_mul_equiv, submatrix_mul_equiv]
    ext i j
    rw [operators, resize, dite_eq_left rfl, RingHom.mapMatrix_apply, Matrix.map_apply]
    change ((R.U e).val i j : ℂ) = _
    rw [R.entry,changed,Matrix.mul_smul, Matrix.smul_mul]
    rfl
  · have ht : d.dim (d.dst e) ≠ r := fun h => hs ((same_dim hd e).symm.trans h)
    rw [atSize,dite_eq_right ht,atSize,dite_eq_right hs,System.model,
      dite_eq_right (fun h => hs h.2),factor,ite_eq_right hs,operators,resize,dite_eq_right hs]
    simp

def reduced (r : ℕ) (e : E) := Cover.reduce O r (R.operators r e)

theorem integral_coherent (ht : d.Tested) (r : ℕ) :
    Coherent d.src d.dst (fun e => O.subtype.mapMatrix (R.operators r e).val) := by
  simp_rw [R.model]
  exact Coherent.rebase (Coherent.scale (coherent_model hd ht r) (F.factor_ne_zero r)) _
    (F.atSize_unit r)

theorem coherent (ht : d.Tested) (r : ℕ) (hr : 0 < r) :
    Coherent d.src d.dst (fun e => (R.reduced r e).val) := by
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  apply Coherent.reduce (U := R.operators r)
  exact R.integral_coherent ht r

theorem compare (ht : d.Tested) {r : ℕ} (hr : 0 < r) {s t : S}
    (p : Walk d.src d.dst s t es) (q : Walk d.src d.dst s t fs) (hl : es.length = fs.length) :
    ∃ a : ResidueField O, a ≠ 0 ∧ (Cover.read (R.reduced r) fs).val =
      a • (Cover.read (R.reduced r) es).val := by
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨a,ha⟩ := R.integral_coherent ht r p q hl
  rw [← Cover.read_matrix, ← Cover.read_matrix] at ha
  unfold reduced
  rw [Cover.read_hom, Cover.read_hom]
  exact Cover.project ha

open Detector

variable {W : S → Type} [∀ u, Fintype (W u)] [∀ u, DecidableEq (W u)]
  {k : Type} [Field k] {r : ℕ} {φ : ResidueField O →+* k} {s : Set k} {z : k}

/-- The family for one atom dimension can use arbitrary ambient slot
dimensions. No global condition is imposed on the slots of other sizes. -/
structure Family (R : F.Table hd) (W : S → Type) [∀ u, Fintype (W u)]
    [∀ u, DecidableEq (W u)] (r : ℕ) (φ : ResidueField O →+* k) (s : Set k) (z : k) where
  algebra : ∀ u, d.dim u = r → k → Realization (Fin r) (W u) k
  localOp : k → E → Cover.GL k r
  varies : ∀ u h, Varies s z (fun t => (algebra u h t).space)
  localRoute : ∀ e (h : d.dim (d.src e) = r), Route s z (algebra _ h)
    (algebra _ ((same_dim hd e).trans h)) (fun t => localOp t e)
  agrees : ∀ t ∈ s, ∀ e, d.dim (d.src e) = r → ∃ a : k, a ≠ 0 ∧
    (localOp t e).val = a • φ.mapMatrix (R.reduced r e).val

namespace Family
variable {R} (L : R.Family W r φ s z) {u v : S}

theorem path (p : Walk d.src d.dst u v es) (hu : d.dim u = r) (hv : d.dim v = r) :
    Route s z (L.algebra u hu) (L.algebra v hv) (fun t => Cover.read (L.localOp t) es) := by
  induction p with
  | nil u =>
    obtain ⟨E,hE,hp⟩ := L.varies u hu
    have h1 := Regular.constant (s \ E) z (1 : Matrix (W u × W u) (W u × W u) k)
    refine ⟨E,hE,Passage.of_equations hp hp h1 h1 ?_⟩
    intro t ht X Y
    change (1 : Matrix _ _ k) *ᵥ (L.algebra u hu t).ambient Y =
      1 *ᵥ (L.algebra u hu t).ambient X ↔ Y = 1 * X * 1
    rw [one_mulVec,one_mulVec,Matrix.one_mul,Matrix.mul_one,(L.algebra _ _ t).faithful.eq_iff]
  | cons e _ ih =>
    exact (L.localRoute e hu).compose (ih ((same_dim hd e).trans hu) hv)

theorem scale (p : Walk d.src d.dst u v es) (hu : d.dim u = r) (t : k) (ht : t ∈ s) :
    ∃ a : k, a ≠ 0 ∧ (Cover.read (L.localOp t) es).val =
      a • φ.mapMatrix (Cover.read (R.reduced r) es).val := by
  induction p with
  | nil =>
    refine ⟨1,one_ne_zero,?_⟩
    simp [Cover.read]
  | cons e _ ih =>
    obtain ⟨a,ha,he⟩ := ih ((same_dim hd e).trans hu)
    obtain ⟨b,hb,hf⟩ := L.agrees t ht e hu
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    rw [Cover.read,Cover.read,Units.val_mul,Units.val_mul,he,hf,map_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem projective (ht : d.Tested) (hs : s.Infinite)
    (p : Walk d.src d.dst u v es) (q : Walk d.src d.dst u v fs) (hl : es.length = fs.length)
    (hu : d.dim u = r) (hv : d.dim v = r) :
    ∃ c : k, c ≠ 0 ∧ (Cover.read (L.localOp z) fs).val =
      c • (Cover.read (L.localOp z) es).val := by
  have hr : 0 < r := hu ▸ d.positive u
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  apply (L.path q hu hv).projective (L.path p hu hv) hs
  intro t hts
  obtain ⟨a,ha,he⟩ := L.scale p hu t hts
  obtain ⟨b,hb,hf⟩ := L.scale q hu t hts
  obtain ⟨c,hc,hg⟩ := R.compare ht hr p q hl
  refine ⟨b * φ c / a,div_ne_zero (mul_ne_zero hb (fun h => hc ((map_eq_zero_iff φ φ.injective).mp h))) ha,?_⟩
  rw [he,hf,hg,Restrict.scale,smul_smul,smul_smul,div_mul_cancel₀ _ ha]

/-- Every lap of a prescribed sequence of transitions has the same
trace-zero test on the reduced pairs and at the geometric limit. -/
theorem trace (hs : s.Infinite) (p : Walk d.src d.dst u u es) (hu : d.dim u = r)
    (hr : (r : k) ≠ 0) :
    (Cover.read (R.reduced r) es).val.trace = 0 ↔ (Cover.read (L.localOp z) es).val.trace = 0 := by
  have hpos : 0 < r := hu ▸ d.positive u
  let : Nonempty (Fin r) := ⟨⟨0,hpos⟩⟩
  let P := Units.map (RingHom.mapMatrix (m := Fin r) φ).toMonoidHom (Cover.read (R.reduced r) es)
  have he : P.val.trace = φ (Cover.read (R.reduced r) es).val.trace := by
    change (φ.mapMatrix _).trace = _
    simp only [Matrix.trace, Matrix.diag_apply,RingHom.mapMatrix_apply, Matrix.map_apply,map_sum]
  rw [← map_eq_zero_iff φ φ.injective, ← he]
  exact (L.path p hu hu).trace (P := P) hs (L.scale p hu) (by rwa [Fintype.card_fin])

end Family
end Table
end Chain.System.AlgebraicFrames
end
end Holant.Residual

import Holant.ResidualJoinSlots
import Holant.ResidualStarFactor

/-!
# Lifting the joined factors back to the wire

The map from a frontier site to the wire is multiplicative on the
transferable actions. A similarity can change adjoints, so we first
identify its image with the actual intersection, then use adjoint
closure of that intersection to obtain unitary coordinates.
-/

namespace Holant.Residual
open Matrix Measurement Classical
open scoped Kronecker
noncomputable section

variable {A D P E J : Type} [Fintype A] [Fintype D] [DecidableEq D]

theorem ColumnFull.marginal {L : Matrix A D ℂ} (h : ColumnFull L) :
    IsUnit (Lᵀ * (Lᵀ)ᴴ) := (row_full_iff _).mpr fun _ _ he => h.cancel_transpose he

theorem Realizes.star [Fintype E] [DecidableEq E] {T : TraceEmbedding E D} {p : Sq D → Prop}
    (h : Realizes T p) {X : Sq D} (he : p X) : p Xᴴ := by
  obtain ⟨Y, rfl⟩ := (h.image X).mp he
  exact (h.image _).mpr ⟨Yᴴ, (h.adjoint Y).symm⟩

namespace Join
variable [Fintype P] [DecidableEq A] {L : Matrix (P × A) D ℂ}

def Carries (L : Matrix (P × A) D ℂ) (X : Sq P) (K : Sq D) :=
  (X ⊗ₖ (1 : Sq A)) * L = L * K

def Shared (L : Matrix (P × A) D ℂ) (K : Sq D) := ∃ X, Carries L X K

omit [DecidableEq D] in
theorem Carries.mul {X Y : Sq P} {K N : Sq D} (hx : Carries L X K) (hy : Carries L Y N) :
    Carries L (X * Y) (K * N) := by
  unfold Carries at *
  rw [← Matrix.one_mul (1 : Sq A), mul_kronecker_mul, Matrix.mul_assoc, hy,
    ← Matrix.mul_assoc, hx, Matrix.mul_assoc]

theorem Carries.comm (hl : ColumnFull L) {X Y : Sq P} {K N : Sq D}
    (hx : Carries L X K) (hy : Carries L Y N) (he : X * Y = Y * X) : K * N = N * K := by
  have hh := hx.mul hy
  rw [he] at hh
  exact hl.cancel (hh.symm.trans (hy.mul hx))

def wire (hl : ColumnFull L) : Sq P →ₗ[ℂ] Sq D where
  toFun X := hl.back * ((X ⊗ₖ (1 : Sq A)) * L)
  map_add' X Y := by rw [add_kronecker, Matrix.add_mul, Matrix.mul_add]
  map_smul' z X := by rw [smul_kronecker, Matrix.smul_mul, Matrix.mul_smul]; rfl

theorem Carries.wire_eq (hl : ColumnFull L) {X : Sq P} {K : Sq D} (h : Carries L X K) :
    wire hl X = K := by
  change hl.back * ((X ⊗ₖ (1 : Sq A)) * L) = K
  rw [show (X ⊗ₖ (1 : Sq A)) * L = _ from h, ← Matrix.mul_assoc, hl.left, Matrix.one_mul]

variable [DecidableEq P]

def site (L : Matrix (P × A) D ℂ) : Sq D →ₗ[ℂ] Sq P where
  toFun K := flatten (L * K) * (flatten L)ᴴ * (flatten L * (flatten L)ᴴ)⁻¹
  map_add' K N := by
    have hh : flatten (L * (K + N)) = flatten (L * K) + flatten (L * N) := by
      ext; simp [flatten, Matrix.mul_add]
    rw [hh, Matrix.add_mul, Matrix.add_mul]
  map_smul' z K := by
    have hh : flatten (L * (z • K)) = z • flatten (L * K) := by
      ext; simp [flatten, Matrix.mul_smul]
    rw [hh, Matrix.smul_mul, Matrix.smul_mul]; rfl

omit [DecidableEq D] in
theorem Carries.site_eq (hu : IsUnit (flatten L * (flatten L)ᴴ)) {X : Sq P} {K : Sq D}
    (h : Carries L X K) : site L K = X := by
  have he : flatten (L * K) = X * flatten L := by
    ext p ⟨a, d⟩
    rw [flatten_action]
    exact congrArg (fun M => M (p, a) d) h.symm
  change flatten (L * K) * (flatten L)ᴴ * (flatten L * (flatten L)ᴴ)⁻¹ = X
  rw [he, Matrix.mul_assoc X, Matrix.mul_assoc X,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]

variable {V : J → Type} [Fintype J] [DecidableEq J] [∀ j, Fintype (V j)]
  {R : Matrix (∀ j, V j) D ℂ}

theorem shared_size (hl : ColumnFull L) (hr : ColumnFull R)
    (hu : IsUnit (flatten L * (flatten L)ᴴ)) :
    Module.finrank ℂ (Submodule.span ℂ {K | Shared L K}) =
      Module.finrank ℂ (Submodule.span ℂ {X | Through (row (L * Rᵀ)) (far J) X}) := by
  apply le_antisymm
  · apply le_trans _ (Submodule.finrank_map_le (wire hl) _)
    apply Submodule.finrank_mono
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro K ⟨X, hx⟩
    exact ⟨X, (whole hl hr _).mpr ⟨K, hx⟩, hx.wire_eq hl⟩
  · apply le_trans _ (Submodule.finrank_map_le (site L) _)
    apply Submodule.finrank_mono
    rw [Submodule.map_span]
    apply Submodule.span_mono
    intro X hx
    obtain ⟨K, hk⟩ := (whole hl hr X).mp hx
    exact ⟨K, ⟨X, hk⟩, Carries.site_eq hu hk⟩

def Intersection (L : Matrix (P × A) D ℂ) (R : Matrix (∀ j, V j) D ℂ) (j : J) (K : Sq D) :=
  Shared L K ∧ ToSlot Rᵀ j K

variable [Nonempty D] [Nonempty P] [Fintype E] [DecidableEq E] [Nonempty E]
  {j : J} {T : TraceEmbedding E P}

omit [Nonempty P] [Nonempty D] [Nonempty E] in
theorem lifted (hl : ColumnFull L) (hr : ColumnFull R)
    (ht : Realizes T (ToSlot (row (L * Rᵀ)) (some j))) :
    ∃ G : Sq E →ₐ[ℂ] Sq D, ∀ K, K ∈ G.range ↔ Intersection L R j K := by
  have he (X : Sq E) : Carries L (T.repr X) (wire hl (T.repr X)) ∧
      ToSlot Rᵀ j (wire hl (T.repr X)) := by
    obtain ⟨K, hk, hs⟩ := (one hl hr _ j).mp ((ht.image _).mpr ⟨X, rfl⟩)
    rw [Carries.wire_eq hl hk]
    exact ⟨hk, hs⟩
  have hn : (wire hl).comp T.repr 1 = 1 := by
    rw [LinearMap.comp_apply, ht.unital]
    apply Carries.wire_eq
    rw [Carries, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  have hm (X Y : Sq E) : (wire hl).comp T.repr (X * Y) =
      (wire hl).comp T.repr X * (wire hl).comp T.repr Y := by
    rw [LinearMap.comp_apply, T.mul]
    exact ((he X).1.mul (he Y).1).wire_eq hl
  refine ⟨AlgHom.ofLinearMap _ hn hm, fun K => ?_⟩
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨⟨_, (he X).1⟩, (he X).2⟩
  · rintro ⟨⟨X, hx⟩, hs⟩
    obtain ⟨Y, rfl⟩ := (ht.image _).mp ((one hl hr X j).mpr ⟨K, hx, hs⟩)
    exact ⟨Y, hx.wire_eq hl⟩

omit [Nonempty P] in
theorem factor (hl : ColumnFull L) (hr : ColumnFull R)
    (ha : ∀ K, Shared L K → Shared L Kᴴ)
    (hb : ∀ K, ToSlot Rᵀ j K → ToSlot Rᵀ j Kᴴ)
    (ht : Realizes T (ToSlot (row (L * Rᵀ)) (some j))) :
    ∃ G : TraceEmbedding E D, Realizes G (Intersection L R j) := by
  obtain ⟨G, hg⟩ := lifted hl hr ht
  have hc : Factor.Closed G := by
    intro X
    obtain ⟨hx, hy⟩ := (hg _).mp ⟨X, rfl⟩
    exact (hg _).mpr ⟨ha _ hx, hb _ hy⟩
  obtain ⟨U, hU⟩ := hc.realize
  exact ⟨U, hU.unital, hU.adjoint, fun K => (hg K).symm.trans (hU.image _)⟩

end Join
end
end Holant.Residual

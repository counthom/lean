import Holant.FixedTagged

/-! # An invertible cut drawing with one fixed word at each vertex -/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {t : Choice N} {c : Closed R N}

namespace Frozen

def HasUnit (z : Data R N) (i : X) (j : (N i).I) (r : (edgeAt N i j).I) :=
  ∃ M, ReturnAt z i j r M ∧ IsUnit M

variable {i : X} {j : (N i).I} {s : (edgeAt N i j).I}

theorem HasUnit.lift (m : HasUnit y i j s) (h : InOrbit (Vertex.wire (vertices R N)) x y) :
    HasUnit x i j s := by
  obtain ⟨v,hv⟩ := h.replay
  obtain ⟨M,r,l⟩ := m
  obtain ⟨B,hB,e⟩ := ReturnAt.lift hv r
  exact ⟨_,hB,(Matrix.isUnit_iff_isUnit_det _).mpr
    ((e.det hv.1) ▸ (Matrix.isUnit_iff_isUnit_det M).mp l)⟩

theorem HasUnit.unscale (b : X → ℂ) (m : HasUnit (rescale y b) i j s) :
    HasUnit y i j s := by
  obtain ⟨M,r,g⟩ := m
  have nm (v : Table) (k : v ∈ catalogue (rescale y b)) :
      Draw ⊤ (catalogue y) v.slots v.val := by
    obtain ⟨z,rfl⟩ := mem_listed.mp k
    exact .scale (b z.1) trivial (.named (mem_listed.mpr ⟨z,rfl⟩))
  cases r with
  | cut r L l =>
    change IsUnit ((b i • (piece R N i r).row j (y ⟨i,r⟩)) * L) at g
    rw [Matrix.smul_mul] at g
    exact ⟨_,ReturnAt.cut (x := y) (i := i) (j := j) r L (Draw.expand nm l),unit_smul_cancel g⟩

theorem stable_unit (s : StableCones ⊤ (catalogue y))
    (i : X) (j : (N i).I) (r : (N i).label.ι)
    (u : IsUnit (slotGram (row R N y i r) j)) : HasUnit y i j ((N i).sector r j) := by
  let L := (piece R N i r).row j (y ⟨i,r⟩)
  have f : HasMap ⊤ (catalogue y) (word R N i r j) (tailPack (word R N i r) j).slots.dual L := by
    unfold HasMap
    rw [Bundle.dual_dual]
    exact row_draw y i r j
  have l : IsUnit (L * Lᴴ) := by
    have e : L * Lᴴ = slotGram (row R N y i r) j :=
      Path.gram_reindex (rowAt (row R N y i r) j) (tailPack (word R N i r) j).place.symm
    exact e.symm ▸ u
  obtain ⟨M,d,v⟩ := close_unit ((coneMap_of_has f).adjoint s) l
  exact ⟨_,ReturnAt.cut (x := y) (i := i) (j := j) r M d,v⟩

theorem invertible (h : Minimum k k' Γ R N x y) (f : Regular y) (a : c.Admissible y t)
    (i : X) (j : (N i).I) : HasUnit (select t x) i j ((N i).sector (t i) j) := by
  have b := balanced h f a
  have d : StableCones ⊤ (catalogue (normalized y t)) := typed_replica ((tagged c t _).all b) ⊤
  apply HasUnit.lift _ (select_limit t h.orbit)
  apply HasUnit.unscale (factor y t)
  apply stable_unit d i j ()
  let z := factor y t i
  have n : z ≠ 0 := factor_ne a _
  let L := rowAt (row R N y i (t i)) j
  change IsUnit ((z • L) * (z • L)ᴴ)
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have u : IsUnit (L * Lᴴ) := (f i).full (h.display i) ⟨t i,a.2 i⟩ j
  rw [Matrix.isUnit_iff_isUnit_det,det_smul]
  exact ((isUnit_iff_ne_zero.mpr (mul_ne_zero n (star_ne_zero.mpr n))).pow _).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp u)

theorem HasUnit.returns (u : HasUnit y i j s) : Returns y i j s := by
  obtain ⟨M,m,l⟩ := u
  exact Returns.of_unit (Submodule.subset_span m) l

theorem returns (h : Minimum k k' Γ R N x y) (f : Regular y) (a : c.Admissible y t)
    (i : X) (j : (N i).I) : Returns (select t x) i j ((N i).sector (t i) j) :=
  (invertible h f a i j).returns

end Frozen
end Holant.Layout.Network

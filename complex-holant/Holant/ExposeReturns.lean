import Holant.FoldLimit

/-!
# Exposing independent labels and oblique sectors preserves full cuts

An annihilator of one sector at the separated minimum extends by zero
to an annihilator of the corresponding slot in the sum. The latter
vanishes because the sum is in the orbit closure of the old graph.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Compression

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ Δ : Menu} {x y : Data R N}

variable {i : X} {j : (N i).I} {s : (edgeAt N i j).I}

theorem kill_word (L : Sq ((edgeAt N i j).V s))
    (h : ∀ t, L * (words y i).rows j s t = 0) (t : (N i).label.ι) :
    extendBy (frameAt R N i j s) L * rowAt (full R N y i t) j = 0 := by
  rw [full,row_frame,← Matrix.mul_assoc,← Matrix.mul_assoc,extendBy,
    Matrix.mul_assoc _ (frameAt R N i j s)ᴴ]
  by_cases e : (N i).sector t j = s
  · subst s
    have f := (edgeAt N i j).frame_target ((N i).sector t j) ((N i).sign j)
    change _ * ((target R N i t j)ᴴ * target R N i t j) * _ * _ = _
    have g : Frame (target R N i t j) := f
    rw [g.eq,Matrix.mul_one,Matrix.mul_assoc (frameAt R N i j _)]
    have r : L * rowAt (row R N y i t) j = 0 := by
      by_cases a : row R N y i t ≠ 0
      · exact h ⟨⟨t,a⟩,rfl⟩
      rw [not_ne_iff.mp a]
      exact Matrix.mul_zero _
    rw [r,Matrix.mul_zero,Matrix.zero_mul]
  have z : (frameAt R N i j s)ᴴ * target R N i t j = 0 :=
    off_target _ (Ne.symm e) _
  rw [z,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]

theorem supported_after_sum (r : Returns (assemble y) i j ()) :
    IsUnit (∑ t, (words y i).rows j s t * ((words y i).rows j s t)ᴴ) := by
  apply supported_of_separation
  intro L h
  let B := frameAt R N i j s
  have e : extendBy B L = 0 := by
    apply r.separate
    rintro ⟨⟨t,ht⟩,eq⟩
    change extendBy B L * rowAt (tensor (assemble y) i) j = 0
    rw [assemble,tensor_pack,rowAt_sum,Matrix.mul_sum]
    exact Finset.sum_eq_zero fun t _ => kill_word L h t
  have f : Frame B := (edgeAt N i j).frame_target s _
  rw [← f.restrict_extend L,e,restrictGate,Matrix.mul_zero,Matrix.zero_mul]

theorem returns_after_sum (r : Returns (collapse x) i j ()) : Returns x i j s := by
  obtain ⟨y,h,g⟩ := word_minimum x
  exact (returns_of_support g (supported_after_sum (r.transport (assemble_limit h)))).lift h

theorem full_after_sum (f : FullCuts (collapse x)) : FullCuts x :=
  fun i j _ => returns_after_sum (f i j ())

end Holant.Layout.Network

import Holant.SeparatedBalance

/-!
# Fullness in both directions for duplicate sector labels

The common label on two slots prevents a cross term in either
marginal. This gives a converse to the general exposure theorem
under a local hypothesis on the sector assignments alone.
-/

open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Compression

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ Δ : Menu} {x y : Data R N}

theorem target_total {A : Type} [Fintype A] [DecidableEq A] (T : Sectors A) (b : Bool) :
    ∑ r, T.target r b * (T.target r b)ᴴ = 1 := by
  have g (r) : T.target r b = T.E r := by
    ext a j
    exact T.column r b j a
  simpa only [g] using T.cover

theorem Separated.injective (d : Separated N) (i : X) (j : (N i).I)
    (f : ∀ s, Returns y i j s)
    (L : Sq (endpoint R N i j))
    (h : L * rowAt (tensor (assemble y) i) j = 0) : L = 0 := by
  have r (t : (N i).label.ι) :
      L * target R N i t j * rowAt (row R N y i t) j = 0 := by
    rw [Matrix.mul_assoc,← d.extract,← Matrix.mul_assoc,h,Matrix.zero_mul]
  have e (s : (edgeAt N i j).I) : L * frameAt R N i j s = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    apply (f s).separate
    rintro ⟨⟨t,_⟩,rfl⟩
    rw [Matrix.mul_assoc]
    have w := r t
    change _ * (L * target R N i t j * rowAt (row R N y i t) j) = 0
    rw [w,Matrix.mul_zero]
  have g : (∑ s, frameAt R N i j s * (frameAt R N i j s)ᴴ) = 1 :=
    target_total (edgeAt N i j) ((N i).sign j)
  rw [← Matrix.mul_one L,← g,Matrix.mul_sum]
  exact Finset.sum_eq_zero fun s _ => by rw [← Matrix.mul_assoc,e,Matrix.zero_mul]

theorem Separated.returns (d : Separated N) (i : X) (j : (N i).I)
    (f : ∀ s, Returns x i j s) : Returns (collapse x) i j () := by
  obtain ⟨y,h,g⟩ := word_minimum x
  apply Returns.lift _ (assemble_limit h)
  have b := d.balanced g
  have t := b.reverse (row_draw (assemble y) i () j)
  rw [Bundle.dual_pair] at t
  have r := close_span (x := assemble y) (i := i) (j := j) () (Replica.Space.perm (.comm _ _) t)
  change cutRow (assemble y) i j * (cutRow (assemble y) i j)ᴴ ∈ returnSpan (assemble y) i j () at r
  apply Returns.of_unit r
  have b₁ : cutRow (assemble y) i j * (cutRow (assemble y) i j)ᴴ = slotGram (tensor (assemble y) i) j :=
    Path.gram_reindex (rowAt (tensor (assemble y) i) j) (tailPack (site (physicalTypes R) (layout N) i) j).place.symm
  rw [b₁,slotGram,row_full_iff]
  intro A B e
  apply sub_eq_zero.mp
  apply d.injective i j (fun s => (f s).transport h)
  rw [Matrix.sub_mul]
  exact sub_eq_zero.mpr e

theorem Separated.full_iff (d : Separated N) :
    FullCuts (collapse x) ↔ FullCuts x :=
  ⟨full_after_sum,fun f i j _ => d.returns i j (f i j)⟩

end Holant.Layout.Network

import Holant.InputBalance

/-! # A compatible active image for each edge of the source -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}

variable {c : Closed G} {v : Values (catalogue x)}

/-- The same polynomial witnesses the oblique projection at the
source and the projection onto the active space at the minimum. -/
structure Image (x y : State W G) (v : Values (catalogue x)) (c : Closed G) (e : E)
    (P Q : Sq (W e).ι) (I : Type) [Fintype I] [DecidableEq I] (F : Matrix (W e).ι I ℂ) : Prop where
  point : ConeMap ⊤ (catalogue x) (tag W e) (tag W e) P
  carry : Carries (catalogue x) v (tag W e) P Q
  idem : IsIdempotentElem P
  matchFrame : Aligned Q F
  fixes : F * Fᴴ * marginal c y (e,true) = marginal c y (e,true)
  unit : IsUnit (restrictGate F (marginal c y (e,true)))

abbrev cutRow (y : State W G) (i : X) (j : (G i).I) :=
  (panelAt W G i).row j (y ⟨i,()⟩)

theorem cut_ne (h : ∀ i, tensor y i ≠ 0) (i : X) (j : (G i).I) : cutRow y i j ≠ 0 := by
  intro u
  apply rowAt_ne (h i) j
  ext a z
  have t := congrArg (fun M => M a ((tailPack (site W G i) j).place z)) u
  simp only [cutRow,Packing.row,submatrix_apply,Equiv.symm_apply_apply,id_eq,Matrix.zero_apply] at t
  exact t

theorem cut_marginal (c : Closed G) (y : State W G) (i : X) (j : (G i).I) :
    cutRow y i j * (cutRow y i j)ᴴ = marginal c y ((G i).edge j,(G i).sign j) := by
  rw [marginal_at]
  exact Path.gram_reindex _ (tailPack (site W G i) j).place.symm

theorem compatible {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype I]
    [DecidableEq I] [Nonempty I] {F : Matrix A I ℂ} {M : Matrix A B ℂ} {a : Bundle A} {b : Bundle B}
    (h : Follows (wires W G) x y v) (s : StableCones ⊤ (catalogue y))
    (hf : ActiveFrame M F) (m : HasMap ⊤ (catalogue y) a b M) :
    ∃ P Q, ConeMap ⊤ (catalogue x) a a P ∧ Carries (catalogue x) v a P Q ∧
      IsIdempotentElem P ∧ Aligned Q F := by
  obtain ⟨L,hL,r⟩ := hf.partner s m
  obtain ⟨T,ht,t⟩ := lift_draw h (m.mul hL)
  have f := ht.carries (a := a) v
  rw [t] at f
  obtain ⟨P,Q,g,b,z,w⟩ := f.images h.1
  have d : Has ⊤ (catalogue x) a (square (T (initial (catalogue x)))) := ht.source
  exact ⟨P,Q,(coneMap_of_has d).power w,g,b.idem,hf.aligned r z⟩

set_option maxHeartbeats 550000 in
theorem edge_image (c : Closed G) (u : Balanced y) (nz : ∀ i, tensor y i ≠ 0)
    (h : Follows (wires W G) x y v) (e : E) :
    ∃ (P Q : Sq (W e).ι) (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
      (F : Matrix (W e).ι I ℂ), Image x y v c e P Q I F := by
  obtain ⟨⟨i,j⟩,he⟩ := c.surjective (e,true)
  obtain ⟨rfl,hj⟩ := Prod.mk.inj he
  change (G i).sign j = true at hj
  obtain ⟨I,fi,d,n,F,hF⟩ := active_frame (cut_ne nz i j)
  have f : HasMap ⊤ (catalogue y) (site W G i j) (tailPack (site W G i) j).slots.dual
      (cutRow y i j) := by
    unfold HasMap
    rw [Bundle.dual_dual]
    exact row_draw y i () j
  obtain ⟨P,Q,a,g,b,z⟩ := compatible h (u.stable c) hF f
  unfold site at a g
  rw [hj,Bundle.side_t] at a g
  have e := cut_marginal c y i j
  rw [hj] at e
  refine ⟨P,Q,I,fi,d,n,F,a,g,b,z,?_,?_⟩
  · rw [← e,← Matrix.mul_assoc,hF.fixes]
  rw [← e]
  exact hF.unit

end Holant.Layout.Compression

import Holant.PackedCompression

/-!
# One opposite label pair per vertex

The label pair cancels in the first variation. At every physical port
the variation is the sum of those of the separate words.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {A B Z : Type} {a : Bundle A} {b : Bundle B} {z : Bundle Z}

theorem dual_local (M : ArrayM) (a : Bundle A) :
    localSum M a.dual = -(localSum M a)ᵀ := by
  induction a with
  | empty => simp [Bundle.dual,localSum]
  | atom I n s => cases s <;> simp [Bundle.dual,localSum]
  | pair a b ha hb =>
    rw [Bundle.dual_pair,localSum,ha,hb,localSum]
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases h : i = j <;> by_cases l : u = v <;> simp [one_apply,h,l,eq_comm,add_comm]

variable [Fintype Z] [DecidableEq Z] [Fintype A]

def labelPair (f : Z → A → ℂ) (i : A × Z × Z) := if i.2.1 = i.2.2 then f i.2.1 i.1 else 0

def labelled (z : Bundle Z) (a : Bundle A) (f : Z → A → ℂ) :=
  tab (a ⊙ₕ ends z) (labelPair f)

omit [Fintype A] [Fintype Z] in
theorem diagonal_local (M : ArrayM) (z : Bundle Z) (a : Bundle A) (i j : A) (u v : Z) :
    localSum M (a ⊙ₕ ends z) (i,u,u) (j,v,v) =
      if u = v then localSum M a i j else 0 := by
  rw [localSum,ends,localSum,dual_local]
  by_cases h : u = v <;> simp [one_apply,h]

theorem label_moment (M : ArrayM) (z : Bundle Z) (a : Bundle A) (f : Z → A → ℂ) :
    moment M (labelled z a f) = ∑ t, moment M (tab a (f t)) := by
  simp only [labelled,table_moment,dotProduct,mulVec,Pi.star_apply,Fintype.sum_prod_type]
  simp only [labelPair,ite_mul,mul_ite,mul_zero,zero_mul,apply_ite star,star_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,diagonal_local]
  rw [Finset.sum_comm]

theorem label_run (g : Change) (z : Bundle Z) (a : Bundle A) (f : Z → A → ℂ)
    (h : g.matrix z = 1) :
    g.run (a ⊙ₕ ends z) (labelPair f) = labelPair (fun i => g.run a (f i)) := by
  have he := g.dual z
  rw [h,transpose_one,Matrix.one_mul] at he
  rw [g.run_eq,Change.matrix,ends,Change.matrix,h,he,one_kronecker_one]
  funext x
  rcases x with ⟨t,i,j⟩
  simp only [labelPair,Change.run_eq,mulVec,dotProduct,Fintype.sum_prod_type,
    kroneckerMap_apply,one_apply,Prod.mk.injEq]
  by_cases h : i = j <;> simp [mul_ite,ite_mul,h]

  have hn (r : Z) : ¬ (i = r ∧ j = r) := fun h' => h (h'.1.trans h'.2.symm)
  simp [hn]

omit [Fintype A] in
theorem label_slices {Γ : Menu} {k : Subfield ℂ} {f : Z → A → ℂ}
    (h : InCone k Γ (a ⊙ₕ ends z) (labelPair f)) (e : CopyCone k Γ z) :
    Slices k Γ z a f := by
  have t := (h.perm (.symm (.assoc _ _ _))).join (i := z)
    (e.ones.perm (.symm (.unit _)))
  apply (t.perm ((Bundle.Perm.unit _).trans (.comm _ _))).same
  rintro ⟨i,x⟩
  simp [labelPair]

omit [Fintype A] in
theorem pair_slices {Γ : Menu} {k : Subfield ℂ} {f : Z → A → ℂ}
    (h : Slices k Γ z a f) (e : CopyCone k Γ z) :
    InCone k Γ (a ⊙ₕ ends z) (labelPair f) := by
  have t := ((e true false false).perm (.symm (.assoc _ _ _))).join (i := z) h
  apply (t.perm (.comm _ _)).same
  rintro ⟨x,i,j⟩
  by_cases h : i = j <;> simp [labelPair,trip,h]

omit [Fintype Z] [DecidableEq Z] in
theorem moment_lift [Fintype B] (M N : ArrayM) (v : B → ℂ) (L : Matrix A B ℂ)
    (h : restrictGate L (localSum M a) = localSum N b) :
    moment M (tab a (L *ᵥ v)) = moment N (tab b v) := by
  rw [table_moment,table_moment,star_mulVec,← dotProduct_mulVec,← h,restrictGate,
    ← mulVec_mulVec,← mulVec_mulVec]

end Holant.Layout

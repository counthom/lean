import Holant.InvertibleCone

/-!
# Lifting a word on an unexposed space

If each letter acts correctly after a fixed embedding, any product of
their physical implementations acts that way on the image. Appending
a fixed map into that image also takes care of exponent zero.
-/

open Matrix
noncomputable section
namespace Holant.Words
open Classical Replica

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {J : Matrix A B ℂ} {L : Matrix B A ℂ}
  {D : Set (Sq B)} {X Y : Sq A} {M N : Sq B} {w : Word B}

theorem intertwine_pow (he : X*J = J*M) (n : ℕ) : X^n*J = J*M^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Matrix.mul_assoc,he,← Matrix.mul_assoc,ih,Matrix.mul_assoc,pow_succ]

theorem lift_products (h : ∀ M ∈ D, ∃ X, Has k Γ a X ∧ X*J = J*M) (hw : Letters D w)
    (ht : Has k Γ a (J*L)) :
    ∃ v : Word A, v ≠ [] ∧ (∀ t ∈ v, Has k Γ a t.1) ∧
      ∀ M ∈ products w, J*M*L ∈ products v := by
  induction w with
  | nil =>
    refine ⟨[(J*L,false)],by simp,by simpa using ht,?_⟩
    rintro M (hm : M = 1)
    exact ⟨0,1,rfl,by simp [hm]⟩
  | cons t w ih =>
    obtain ⟨X,hx,he⟩ := h _ (hw t List.mem_cons_self)
    obtain ⟨v,_,hv,hs⟩ := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    refine ⟨(X,t.2)::v,by simp,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact hx
      exact hv u hu
    rintro _ ⟨n,M,hm,rfl⟩
    refine ⟨n,_,hs M hm,?_⟩
    have hh : (if t.2 then X^n else X) * J = J * (if t.2 then t.1^n else t.1) := by
      split
      · exact intertwine_pow he _
      exact he
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hh]

theorem lift_closure (h : ∀ M ∈ D, ∃ X, Has k Γ a X ∧ X*J = J*M) (hw : Letters D w)
    (ht : Has k Γ a (J*L)) (hn : N ∈ wordClosure w) (ho : Over k (J*N*L)) :
    Admits k Γ a a (J*N*L) := by
  obtain ⟨v,ne,hv,hs⟩ := lift_products h hw ht
  apply word_admits ne hv _ ho
  refine zClosure_map (F := fun M => J*M*L) (c := entries) (d := entries)
    (Residual.compression_polynomial J L) hn ?_
  rintro _ ⟨t,M,hm,rfl⟩
  rw [Matrix.mul_smul,Matrix.smul_mul]
  exact scaled (S := products v) (hs M hm) t

theorem lift_cone (hd : ∀ M ∈ D, ∀ N ∈ D, M * N ∈ D) (hi : ∀ M ∈ D, IsUnit M)
    (hu : ∃ m, 0 < m ∧ Uniform D m)
    (h : ∀ M ∈ D, ∃ X, Has k Γ a X ∧ X*J = J*M)
    (ht : Has k Γ a (J*L)) (hn : N ∈ cone D) (ho : Over k (J*N*L)) :
    Admits k Γ a a (J*N*L) := by
  obtain ⟨m,hm,hu⟩ := hu
  obtain ⟨w,hw,hv⟩ := words hd hi (cone_nonempty hn) hm hu
  obtain ⟨Y,hy,hw'⟩ := hv _ hn
  refine lift_closure h (fun t h => ?_) ht hw' ho
  rcases List.mem_cons.mp h with rfl|h
  · exact hy
  exact hw t h

omit [DecidableEq A] [DecidableEq B] in
theorem arithmetic_for (Γ : Menu) (J : Matrix A B ℂ) (L : Matrix B A ℂ) :
    ∃ K : Subfield ℂ, BoundedRoots K ∧ Γ.over K ∧ Over K J ∧ Over K L := by
  let f (i : Positions Γ) := (Γ.get i.1).val i.2
  obtain ⟨K,hK,hs⟩ := finite_generators (Finset.univ.image f ∪
    Finset.univ.image (fun i : A × B => J i.1 i.2) ∪
    Finset.univ.image (fun i : B × A => L i.1 i.2))
  refine ⟨K,hK,?_,?_,?_⟩
  · intro t ht i
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
    exact hs _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨j,i⟩,Finset.mem_univ _,rfl⟩)))
  · intro i j
    exact hs _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)))
  · intro i j
    exact hs _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))

omit [DecidableEq A] in
theorem uniform_compression (J : Matrix A B ℂ) (L : Matrix B A ℂ)
    (ho : ∀ M ∈ D, ∃ X, Has k Γ a X ∧ M = L*X*J)
    (hi : ∀ M ∈ D, IsUnit M) : ∃ m, 0 < m ∧ Uniform D m := by
  obtain ⟨K,hK,hg,hj,hl⟩ := arithmetic_for Γ J L
  refine uniform_power hK (fun M hm => ?_) hi
  obtain ⟨X,hx,rfl⟩ := ho M hm
  obtain ⟨c,hc,he⟩ := hx.projective_over hg
  have he' : Over K (c • X) := fun i j => he (i,j)
  exact ⟨c,hc,by simpa only [Matrix.mul_smul,Matrix.smul_mul] using (hl.mul he').mul hj⟩

end Holant.Words

import Holant.Compress

/-!
# Exposing and pinning a finite family of labels

One application of the sector rule supplies the two controls, both signs
of each pin and all orientations of ternary equality. The old names remain
available throughout.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} {a : Bundle A} {b : Bundle B} {k : Subfield ℂ}
  {Γ Δ : Menu}

theorem Draw.applyLeft [Fintype A] {x : A → ℂ} {y : A × B → ℂ}
    (h : Draw k Γ a.dual x) (g : Draw k Γ (a ⊙ₕ b) y) :
    Draw k Γ b (fun j => ∑ i, x i * y (i,j)) := by
  have hw : Draw k Γ (Bundle.empty ⊙ₕ a.dual) (fun p => x p.2) :=
    .perm ((Bundle.Perm.unit _).symm.trans (.comm _ _)) h
  exact Draw.perm ((Bundle.Perm.comm _ _).trans (.unit _)) (.join hw g)

theorem Draw.applyRight [Fintype A] {x : A → ℂ} {y : B × A → ℂ}
    (g : Draw k Γ (b ⊙ₕ a.dual) y) (h : Draw k Γ a x) :
    Draw k Γ b (fun j => ∑ i, y (j,i) * x i) := by
  have hw : Draw k Γ (a ⊙ₕ Bundle.empty) (fun p => x p.1) :=
    .perm (Bundle.Perm.unit _).symm h
  exact Draw.perm (.unit _) (.join g hw)

variable [Fintype I] [Nonempty I] {n : ℕ} {p : I → Sq A}

structure Labels (k : Subfield ℂ) (Γ : Menu) (n : ℕ) (a : Bundle A) (p : I → Sq A) : Prop where
  over : Γ.over k
  read : ∀ s, control n s a p ∈ Γ
  fix : ∀ s (i : I), pin n s i ∈ Γ
  triple : ∀ s, copy (I := I) n 3 s ∈ Γ

theorem LabelOp.over (hp : ∀ i, Over k (p i)) {t : Table} (h : LabelOp n a p t) :
    ∀ i, t.val i ∈ k := by
  cases h with
  | read s => exact fun i => hp _ _ _
  | fix s i =>
    change ∀ j, (if i = j then (1:ℂ) else 0) ∈ k
    intro j
    split <;> simp
  | equality m s =>
    change ∀ j : Tuple I m, (∑ i, if allEq i j then (1:ℂ) else 0) ∈ k
    exact fun _ => k.sum_mem fun _ _ => by split <;> simp

theorem Extends.labels [Fintype A] (q : Sectors A I) (hg : Γ.over k)
    (hp : ∀ i, Over k (q.proj i))
    (h : Has k Γ (a ⊙ₕ a) (agreement q.proj)) :
    ∃ (Δ : Menu) (n : ℕ), Extends k Γ Δ ∧ Labels k Δ n a q.proj := by
  obtain ⟨n,hn⟩ := Γ.fresh_exists
  let L : Menu :=
    (Finset.univ.toList.map fun s => control n s a q.proj) ++
    (Finset.univ.toList.map fun r : Bool × I => pin n r.1 r.2) ++
    (Finset.univ.toList.map fun s => copy (I := I) n 3 s)
  have ho : ∀ t ∈ L, LabelOp n a q.proj t := by
    intro t ht
    simp only [L,List.mem_append,List.mem_map] at ht
    rcases ht with ((⟨s,_,rfl⟩|⟨r,_,rfl⟩)|⟨s,_,rfl⟩)
    · exact .read _
    · exact .fix _ _
    · exact .equality _ _
  have ok : (L ++ Γ).over k := by
    intro t ht
    rcases List.mem_append.mp ht with h₁|h₁
    · exact (ho _ h₁).over hp
    · exact hg _ h₁
  refine ⟨L ++ Γ,n,⟨(Reach.start hg).next (.sectors a n hn q hp h L ho) ok,
    List.subset_append_right _ _⟩,ok,?_,?_,?_⟩
  · intro s
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨s,by simp,rfl⟩)))
  · intro s i
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(s,i),by simp,rfl⟩)))
  · intro s
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s,by simp,rfl⟩))

abbrev label (I : Type) [Finite I] [Nonempty I] (n : ℕ) : Bundle I := Bundle.atom I n true

namespace Labels

variable (h : Labels k Γ n a p)
include h

theorem controlDraw (s) : Draw k Γ (Bundle.atom I n s ⊙ₕ ends a)
    (fun z => p z.1 z.2.1 z.2.2) := .named (h.read s)

theorem pinDraw (s) (x : I) : Draw k Γ (Bundle.atom I n s)
    (fun y => if x = y then 1 else 0) := .named (h.fix s x)

theorem project (x : I) : Has k Γ a (p x) := by
  have e := Draw.applyLeft (a := label I n) (h.pinDraw false x) (h.controlDraw true)
  simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using e

theorem copyDraw (r s t : Bool) :
    Draw k Γ (Bundle.atom I n r ⊙ₕ Bundle.atom I n s ⊙ₕ Bundle.atom I n t)
      (fun z => if z.1 = z.2.1 ∧ z.1 = z.2.2 then 1 else 0) := by
  have h₀ : Draw k Γ (Bundle.atom I n r ⊙ₕ Bundle.atom I n s ⊙ₕ Bundle.atom I n t ⊙ₕ Bundle.empty)
      (fun z => ∑ i : I, if z.1 = i ∧ z.2.1 = i ∧ z.2.2.1 = i ∧ True then (1:ℂ) else 0) :=
    by
      apply Draw.named
      have ht := h.triple ![r,s,t]
      unfold copy at ht
      simp only [signed,Matrix.cons_val_zero,Matrix.cons_val_succ,allEq] at ht
      convert ht using 2
      apply congrArg (tab _)
      funext z
      apply Finset.sum_congr rfl
      intro i _
      split <;> rename_i hh
      · simp [hh]
      · simp only [hh,ite_false]
  have e := Draw.perm (.prod (.refl _) (.prod (.refl _) (.unit _))) h₀
  have he (x y z : I) : (∑ i : I, if x = i ∧ y = i ∧ z = i ∧ True then (1:ℂ) else 0) =
      if x = y ∧ x = z then 1 else 0 := by
    rw [Fintype.sum_eq_single x]
    · simp [eq_comm]
    · intro i hi
      simp [Ne.symm hi]
  change Draw k Γ _ (fun z : I × I × I => ∑ i : I,
    if z.1 = i ∧ z.2.1 = i ∧ z.2.2 = i ∧ True then (1:ℂ) else 0) at e
  simpa only [he] using e

end Labels
end Holant

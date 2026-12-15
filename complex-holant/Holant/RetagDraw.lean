import Holant.RetagBundles

/-! # A permutation of tags carries all finite diagrams and prescribed new names -/

open Matrix
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} {k : Subfield ℂ} {Γ Δ Λ : Menu} {a : Bundle A} {b : Bundle B}
    {σ τ : Equiv.Perm ℕ} {m n : ℕ}

theorem Draw.retag {x : A → ℂ} (h : Draw k Γ a x) (σ : Equiv.Perm ℕ) :
    Draw k (Menu.retag σ Γ) (a.rename σ) x := by
  induction h with
  | named h => exact .named (List.mem_map_of_mem (f := Table.retag σ) h)
  | scalar z h => exact .scalar z h
  | wire n s h =>
    obtain ⟨u,g,h⟩ := h
    exact .wire (σ n) s ⟨Table.retag σ u,List.mem_map_of_mem g,Bundle.uses_retag h σ⟩
  | scale z h _ ih => exact .scale z h ih
  | pair _ _ ih jh => exact .pair ih jh
  | perm e _ ih => exact .perm (e.retag σ) ih
  | trace _ ih =>
    simp only [Bundle.rename,Bundle.rename_dual] at ih
    exact .trace ih
  | join _ _ ih jh =>
    simp only [Bundle.rename,Bundle.rename_dual] at ih
    exact .join ih jh

theorem HasMap.retag {M : Matrix A B ℂ} (h : HasMap k Γ a b M) (σ : Equiv.Perm ℕ) :
    HasMap k (Menu.retag σ Γ) (a.rename σ) (b.rename σ) M := by
  simpa only [Bundle.rename,Bundle.rename_dual] using Draw.retag h σ

theorem signed_retag (I : Type) [Finite I] [Nonempty I] (σ : Equiv.Perm ℕ)
    (n m : ℕ) (s : Fin m → Bool) : (signed I n m s).rename σ = signed I (σ n) m s := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (Bundle.pair (Bundle.atom I (σ n) (s 0))) (ih (fun i => s i.succ))

theorem Table.retag_arrow (σ : Equiv.Perm ℕ) (a : Bundle A) (b : Bundle B)
    (M : Matrix A B ℂ) :
    retag σ (arrow a b M) = arrow (a.rename σ) (b.rename σ) M := by
  simp only [retag,arrow,tab,Bundle.rename,Bundle.rename_dual]

theorem Table.retag_control [Finite I] [Nonempty I] (σ : Equiv.Perm ℕ) (n : ℕ)
    (s : Bool) (a : Bundle A) (q : I → Sq A) :
    retag σ (control n s a q) = control (σ n) s (a.rename σ) q := by
  simp only [retag,control,tab,Bundle.rename,Bundle.rename_dual]

theorem LabelOp.retag [Fintype I] [Nonempty I] {q : I → Sq A} {t : Table}
    (h : LabelOp n a q t) (σ : Equiv.Perm ℕ) :
    LabelOp (σ n) (a.rename σ) q (t.retag σ) := by
  cases h with
  | read s => rw [Table.retag_control]; exact .read _
  | fix s i => exact .fix s i
  | equality j s =>
    simpa only [Table.retag,copy,tab,signed_retag] using
      (LabelOp.equality (n := σ n) (a := a.rename σ) (q := q) j s)

theorem retag_image [Finite B] [Nonempty B] (σ : Equiv.Perm ℕ) (a : Bundle A) (n : ℕ)
    (J : Matrix A B ℂ) (L : Matrix B A ℂ) :
    Menu.retag σ (imageNames a n J L) = imageNames (a.rename σ) (σ n) J L := by
  simp only [imageNames,Menu.retag,List.map_cons,List.map_nil,Table.retag_arrow,Bundle.rename]

theorem retag_unfold [Fintype A] [Fintype I] [Nonempty I] {q : I → Sq A} {d : Unfold.Parts I}
    (σ : Equiv.Perm ℕ) (a : Bundle A) (n i j : ℕ) (e : Unfold.Code d q) :
    Menu.retag σ (e.names a n i j) = e.names (a.rename σ) (σ n) (σ i) (σ j) := by
  simp only [Unfold.Code.names,Menu.retag,List.map_cons,List.map_nil,Table.retag_arrow,
    Table.retag_control,Bundle.rename]

end Holant

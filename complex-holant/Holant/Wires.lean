import Holant.Spectral

/-!
# Typed wires and ordinary input sets

A bundle remembers the label and variance of every slot. Parentheses are
syntactic. Explicit structural isomorphisms move whole slots only. In
particular, arithmetic on dimensions cannot split a slot.
-/

open Matrix
noncomputable section
namespace Holant
open Classical

variable {A B C D I J : Type}

inductive Bundle : Type → Type 1
  | empty : Bundle Unit
  | atom (I : Type) (name : ℕ) (sign : Bool) [Finite I] [Nonempty I] : Bundle I
  | pair {I J : Type} : Bundle I → Bundle J → Bundle (I × J)

scoped infixr:65 " ⊙ₕ " => Bundle.pair

namespace Bundle

def dual : {I : Type} → Bundle I → Bundle I
  | _, empty => empty
  | _, atom I n s => atom I n (!s)
  | _, pair a b => pair a.dual b.dual

@[simp] theorem dual_dual (a : Bundle A) : a.dual.dual = a := by
  induction a with
  | empty => rfl
  | atom => simp [dual]
  | pair a b ha hb => exact congrArg₂ pair ha hb

@[simp] theorem dual_pair (a : Bundle A) (b : Bundle B) :
    (a ⊙ₕ b).dual = a.dual ⊙ₕ b.dual := rfl

theorem finite (a : Bundle A) : Finite A := by
  induction a <;> infer_instance

theorem nonempty (a : Bundle A) : Nonempty A := by
  induction a <;> infer_instance

def labels : {I : Type} → Bundle I → Finset ℕ
  | _, empty => ∅
  | _, atom _ n _ => {n}
  | _, pair a b => a.labels ∪ b.labels

/-- Renaming does not change the dimension or sign. In rule 1 it is used
only in the direction erasing new tags. -/
def rename (g : ℕ → ℕ) : {I : Type} → Bundle I → Bundle I
  | _, empty => empty
  | _, atom I n s => atom I (g n) s
  | _, pair a b => pair (a.rename g) (b.rename g)

@[simp] theorem rename_id (a : Bundle A) : a.rename id = a := by
  induction a <;> simp_all [rename]

/-- Occurrence of a wire type, independently of its variance. -/
def uses (A : Type) (n : ℕ) : {I : Type} → Bundle I → Prop
  | _, empty => False
  | _, atom I m _ => A = I ∧ n = m
  | _, pair a b => a.uses A n ∨ b.uses A n

/-- Only structural permutations are permitted, with their coordinate
action included in the judgment. -/
inductive Perm : {I J : Type} → Bundle I → Bundle J → (I ≃ J) → Prop
  | refl {I : Type} (a : Bundle I) : Perm a a (Equiv.refl _)
  | comm {I J : Type} (a : Bundle I) (b : Bundle J) : Perm (a ⊙ₕ b) (b ⊙ₕ a) (Equiv.prodComm _ _)
  | assoc {A B C : Type} (a : Bundle A) (b : Bundle B) (c : Bundle C) :
      Perm ((a ⊙ₕ b) ⊙ₕ c) (a ⊙ₕ b ⊙ₕ c) (Equiv.prodAssoc _ _ _)
  | unit {I : Type} (a : Bundle I) : Perm (a ⊙ₕ empty) a (Equiv.prodPUnit _)
  | symm {I J : Type} {a : Bundle I} {b : Bundle J} {e : I ≃ J} : Perm a b e → Perm b a e.symm
  | trans {A B C : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C} {e : A ≃ B} {f : B ≃ C} :
      Perm a b e → Perm b c f → Perm a c (e.trans f)
  | prod {A B C D : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C} {d : Bundle D}
      {e : A ≃ B} {f : C ≃ D} :
      Perm a b e → Perm c d f → Perm (a ⊙ₕ c) (b ⊙ₕ d) (e.prodCongr f)

end Bundle

structure Table where
  ι : Type
  slots : Bundle ι
  val : ι → ℂ

def tab (a : Bundle A) (x : A → ℂ) : Table := ⟨A,a,x⟩

abbrev Menu := List Table

def Menu.uses (Γ : Menu) (I : Type) (n : ℕ) : Prop :=
  ∃ t ∈ Γ, t.slots.uses I n

def Menu.fresh (Γ : Menu) (n : ℕ) : Prop :=
  ∀ t ∈ Γ, n ∉ t.slots.labels

def Menu.over (Γ : Menu) (k : Subfield ℂ) : Prop :=
  ∀ t ∈ Γ, ∀ i, t.val i ∈ k

theorem Menu.fresh_exists (Γ : Menu) : ∃ n, Γ.fresh n := by
  let s := Γ.toFinset.biUnion fun t => t.slots.labels
  refine ⟨s.sup id + 1, fun t ht h => ?_⟩
  have hn : s.sup id + 1 ∈ s := Finset.mem_biUnion.mpr ⟨t,List.mem_toFinset.mpr ht,h⟩
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) hn)

/-- Positive outputs followed by the dual of the input bundle. -/
def arrow (a : Bundle A) (b : Bundle B) (M : Matrix A B ℂ) : Table :=
  tab (a ⊙ₕ b.dual) (fun i => M i.1 i.2)

variable (k : Subfield ℂ) (Γ : Menu)

/-- Finite wiring trees over the same list. The last constructor contracts
a whole bundle and abbreviates successive contractions of its slots. -/
inductive Draw : {I : Type} → Bundle I → (I → ℂ) → Prop
  | named {I : Type} {a : Bundle I} {x : I → ℂ} (h : tab a x ∈ Γ) : Draw a x
  | scalar (c : ℂ) (hc : c ∈ k) : Draw Bundle.empty (fun _ => c)
  | wire {I : Type} [Finite I] [Nonempty I] [DecidableEq I] (n : ℕ) (s : Bool)
      (h : Γ.uses I n) :
      Draw (Bundle.atom I n s ⊙ₕ Bundle.atom I n (!s))
        (fun i => (1 : Sq I) i.1 i.2)
  | scale {I : Type} {a : Bundle I} {x : I → ℂ} (c : ℂ) (hc : c ∈ k) :
      Draw a x → Draw a (fun i => c * x i)
  | pair {I J : Type} {a : Bundle I} {b : Bundle J} {x : I → ℂ} {y : J → ℂ} :
      Draw a x → Draw b y → Draw (a ⊙ₕ b) (fun i => x i.1 * y i.2)
  | perm {I J : Type} {a : Bundle I} {b : Bundle J} {x : I → ℂ} {e : I ≃ J} :
      a.Perm b e → Draw a x → Draw b (fun j => x (e.symm j))
  | trace {I A : Type} [Fintype I] {a : Bundle A} {i : Bundle I} {x : A × I × I → ℂ} :
      Draw (a ⊙ₕ i ⊙ₕ i.dual) x → Draw a (fun j => ∑ r, x (j,r,r))
  | join {I A B : Type} [Fintype I] {a : Bundle A} {b : Bundle B} {i : Bundle I}
      {x : A × I → ℂ} {y : I × B → ℂ} :
      Draw (a ⊙ₕ i.dual) x → Draw (i ⊙ₕ b) y →
      Draw (a ⊙ₕ b) (fun p => ∑ r, x (p.1,r) * y (r,p.2))

abbrev HasMap (a : Bundle A) (b : Bundle B) (M : Matrix A B ℂ) : Prop :=
  Draw k Γ (a ⊙ₕ b.dual) (fun p => M p.1 p.2)

abbrev Has (a : Bundle A) (M : Sq A) : Prop := HasMap k Γ a a M

variable {k Γ} {a : Bundle A} {b : Bundle B} {c : Bundle C}

/-- Several diagrams may depend on the very same names. -/
theorem Draw.mono {Γ' : Menu} (h : Γ ⊆ Γ') {x : A → ℂ} (hx : Draw k Γ a x) :
    Draw k Γ' a x := by
  induction hx with
  | named ht => exact .named (h ht)
  | scalar z hz => exact .scalar z hz
  | wire n s hu =>
    obtain ⟨t,ht,hu⟩ := hu
    exact .wire n s ⟨t,h ht,hu⟩
  | scale z hz _ ih => exact .scale z hz ih
  | pair _ _ ih ik => exact .pair ih ik
  | perm he _ ih => exact .perm he ih
  | trace _ ih => exact .trace ih
  | join _ _ ih ik => exact .join ih ik

theorem Draw.swap {M : Matrix A B ℂ} (h : HasMap k Γ a b M) :
    Draw k Γ (b.dual ⊙ₕ a) (fun p => M p.2 p.1) :=
  .perm (.comm _ _) h

theorem HasMap.mul [Fintype B] {M : Matrix A B ℂ} {N : Matrix B C ℂ}
    (h : HasMap k Γ a b M) (g : HasMap k Γ b c N) : HasMap k Γ a c (M * N) :=
  .join h g

theorem HasMap.scale {M : Matrix A B ℂ} (h : HasMap k Γ a b M)
    {z : ℂ} (hz : z ∈ k) : HasMap k Γ a b (z • M) := Draw.scale z hz h

theorem Draw.marginal [Fintype C] {F : Matrix (A × B) C ℂ}
    (h : Draw k Γ ((a ⊙ₕ b) ⊙ₕ c) (fun i => F i.1 i.2))
    (g : Draw k Γ ((a ⊙ₕ b) ⊙ₕ c).dual (fun i => star (F i.1 i.2))) :
    Has k Γ (a ⊙ₕ b) (F * Fᴴ) := by
  have h' : HasMap k Γ (a ⊙ₕ b) c.dual F := by
    unfold HasMap
    rw [Bundle.dual_dual]
    exact h
  have g' : HasMap k Γ c.dual (a ⊙ₕ b) Fᴴ := .perm (.comm _ _) g
  exact h'.mul g'

theorem Draw.over {x : A → ℂ} (h : Draw k Γ a x) (hΓ : Γ.over k) : ∀ i, x i ∈ k := by
  induction h with
  | named ht => exact hΓ _ ht
  | scalar _ hz => exact fun _ => hz
  | wire => intro i; simp only [one_apply]; split <;> simp
  | scale _ hz _ ih => exact fun i => k.mul_mem hz (ih i)
  | pair _ _ ih ik => exact fun _ => k.mul_mem (ih _) (ik _)
  | perm _ _ ih => exact fun _ => ih _
  | trace _ ih => exact fun _ => k.sum_mem fun _ _ => ih _
  | join _ _ ih ik => exact fun _ => k.sum_mem fun _ _ => k.mul_mem (ih _) (ik _)

theorem Draw.reversed_of_hermitian {H : Sq A} (h : Has k Γ a H) (hH : H.IsHermitian) :
    Draw k Γ (a ⊙ₕ a.dual).dual (fun i => star (H i.1 i.2)) := by
  rw [Bundle.dual_pair, Bundle.dual_dual]
  simp only [hH.apply]
  exact Draw.swap h

theorem Draw.tensorMap {d : Bundle D} {F : Matrix A B ℂ} {G : Matrix C D ℂ}
    (h : HasMap k Γ a b F) (g : HasMap k Γ c d G) :
    HasMap k Γ (a ⊙ₕ c) (b ⊙ₕ d) (Matrix.kronecker F G) := by
  let e := (Bundle.Perm.assoc a b.dual (c ⊙ₕ d.dual)).trans
    ((Bundle.Perm.prod (.refl a) (((Bundle.Perm.assoc b.dual c d.dual).symm.trans
      (.prod (.comm b.dual c) (.refl d.dual))).trans (.assoc c b.dual d.dual))).trans
      (.symm (.assoc a c (b.dual ⊙ₕ d.dual))))
  exact Draw.perm e (.pair h g)

/-- Ordered coordinates, including arity zero. -/
def Tuple (I : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => I × Tuple I n

def signed (I : Type) [Finite I] [Nonempty I] (label : ℕ) :
    (n : ℕ) → (Fin n → Bool) → Bundle (Tuple I n)
  | 0, _ => .empty
  | n+1, s => Bundle.atom I label (s 0) ⊙ₕ signed I label n (fun i => s i.succ)

structure Signature (I : Type) where
  arity : ℕ
  value : Tuple I arity → ℂ

namespace Signature
variable [Finite I] [Nonempty I]

def oriented (f : Signature I) (label : ℕ) (s : Fin f.arity → Bool) : Table :=
  tab (signed I label f.arity s) f.value

/-- Only the input entries are used, with all possible variances. -/
def initial (F : Finset (Signature I)) : Menu :=
  F.toList.flatMap fun f => Finset.univ.toList.map (f.oriented 0)

theorem mem_initial {F : Finset (Signature I)} {f : Signature I} (hf : f ∈ F)
    (s : Fin f.arity → Bool) : f.oriented 0 s ∈ initial F :=
  List.mem_flatMap.mpr ⟨f, Finset.mem_toList.mpr hf,
    List.mem_map.mpr ⟨s, by simp, rfl⟩⟩

theorem initial_over {F : Finset (Signature I)} (hf : ∀ f ∈ F, ∀ i, f.value i ∈ k) :
    (initial F).over k := by
  intro t ht
  obtain ⟨f,hf',ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
  exact hf _ (Finset.mem_toList.mp hf')

end Signature
end Holant

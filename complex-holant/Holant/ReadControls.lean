import Holant.PhysicalControl

/-!
# Reading two block families in a common encoded alphabet
-/

open Matrix
noncomputable section
namespace Holant
open Replica Jets

variable {A B D I K α : Type} {V : α → Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {d : Bundle D} {U : Type} {u : U → K → ℂ}

theorem poly_read [Fintype A] {J : U → Matrix A B ℂ} {F : U → A → Sq D}
    (j : PolyMatrix u J) (h : ∀ i, PolyMatrix u (fun t => F t i)) (b : B) :
    PolyMatrix u (fun t => readLabel (J t) (F t) b) := by
  intro r s
  simp only [readLabel,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact PolyFn.sum fun i => (j i b).mul (h i r s)

theorem read_mul [Fintype A] (E : Matrix I A ℂ) [Fintype I]
    (J : Matrix A B ℂ) (F : I → Sq D) (b : B) :
    readLabel (E*J) F b = readLabel J (readLabel E F) b := by
  simp only [readLabel,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

namespace Reversed
open Residual

variable [Fintype D] [Fintype A] [Fintype B] [∀ a, Fintype (V a)]
  {c : Cuts D V} {J : Matrix A B ℂ} {L : Matrix B A ℂ} {C : Sq B}

def test (J : Matrix A B ℂ) (F G : A → Blocks V) (p : B × B) : Blocks V :=
  fun t => readLabel J (fun i => F i t) p.1 * readLabel J (fun i => G i t) p.2

omit [Fintype B] in
theorem poly_test {J : U → Matrix A B ℂ} {F G : U → A → Blocks V}
    (j : PolyMatrix u J) (h : ∀ i a, PolyMatrix u (fun y => F y i a))
    (g : ∀ i a, PolyMatrix u (fun y => G y i a)) :
    ∀ p, PolyFn u (fun y => familyEntries (test (J y) (F y) (G y)) p) := by
  rintro ⟨⟨i,l⟩,t,r,s⟩
  exact (poly_read j (fun a => h a t) i).mul (poly_read j (fun a => g a t) l) r s

def Presents (c : Cuts D V) (E : Sq A) (U W : Blocks V)
    (X : A → Sq D) (F : A → Blocks V) :=
  ∀ i t, F i t = U t * c.block (readLabel E X i) t * W t

variable {E : Sq A} {P Q : Blocks V} {X Y : A → Sq D} {F G : A → Blocks V}

omit [Fintype B] in
theorem Presents.read (h : Presents c E P Q X F) (J : Matrix A B ℂ) (b : B) (t : α) :
    readLabel J (fun i => F i t) b =
      P t * c.block (readLabel (E*J) X b) t * Q t := by
  rw [read_mul]
  unfold Presents at h
  simp only [readLabel,h,Cuts.block,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

variable [Fintype α] [DecidableEq α] [∀ a, DecidableEq (V a)] [∀ a, Nonempty (V a)]

theorem Bound.encoded [IsAlgClosed k] [ConjField k] [Nonempty B] [DecidableEq A] [DecidableEq B]
    (hr : Bound k Γ d c B) (hq : NoQ k Γ) (hg : Γ.over k)
    (e : L*J = 1) (hp : ConeMap k Γ a a (J*L))
    (hm : ConeMap k Γ a (a ⊙ₕ a)
      (Pattern.change J L (Pattern.tensor (Multiplication.copy B ℂ))))
    (hc : ConeMap k Γ a a.dual (Pattern.cupChange J C)) (hu : IsUnit C)
    (hx : ConeFamily k Γ a.dual d X) (hy : ConeFamily k Γ a.dual d Y) :
    Controls same (c.pairs (readLabel J X) (readLabel J Y)) := by
  let v (M : Matrix A B ℂ) (p : A × B) := M p.1 p.2
  have pm : PolyMatrix v id := fun i j => PolyFn.var v (i,j)
  have he := encoded_dense hq hg e hp hm hc hu
  apply controls_map (F := fun M => c.pairs (readLabel M X) (readLabel M Y))
    (poly_pairs c (poly_read pm (fun _ => .const _ _)) (poly_read pm (fun _ => .const _ _))) he
  rintro M ⟨Δ,b,f,ha,hM⟩
  exact hr.cone f ha.dual ((hx.keep f).read hM) ((hy.keep f).read hM)

omit [Fintype α] [DecidableEq α] [∀ a, Nonempty (V a)] in
theorem presented (hu : ∀ t, P t * Q t = 1) (x : Presents c E P Q X F)
    (y : Presents c E P Q Y G) (J : Matrix A B ℂ)
    (hc : Controls same (c.pairs (readLabel (E*J) X) (readLabel (E*J) Y))) :
    Controls same (test J F G) := by
  let g : Frames V := fun t => ⟨P t,Q t,hu t,mul_eq_one_comm.mp (hu t)⟩
  have he : test J F G =
      transform g (c.pairs (readLabel (E*J) X) (readLabel (E*J) Y)) := by
    funext p t
    rw [test,x.read,y.read,transform,Cuts.pairs,map_mul]
    rfl
  rw [he]
  exact hc.transform g

end Reversed
end Holant

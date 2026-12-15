import Holant.Labels

/-!
# Classical tests built by contraction

Controls on a wire and its dual read a matrix block. Copy tensors turn
classical functions into diagonal matrices. These constructions use no
assumption about the availability of arbitrary classical functions.
-/
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C}
  {Γ : Menu} {k : Subfield ℂ} {n : ℕ}

theorem Draw.without_change {x y : A → ℂ} (h : Draw k Γ a x) (e : ∀ i, x i = y i) :
    Draw k Γ a y := (funext e : x = y) ▸ h

theorem Draw.closeMap [Fintype B] {P : A → Sq B} {T : Sq B}
    (h : Draw k Γ (a ⊙ₕ ends b) (fun z => P z.1 z.2.1 z.2.2))
    (g : Has k Γ b T) : Draw k Γ a (fun x => (P x * T).trace) := by
  have he : Draw k Γ (ends b).dual (fun t => T t.2 t.1) := by
    unfold ends
    rw [Bundle.dual_pair,Bundle.dual_dual]
    exact .perm (.comm _ _) g
  apply Draw.without_change (he.applyLeft (.perm (.comm _ _) h))
  intro i
  simp only [Fintype.sum_prod_type,Equiv.prodComm_symm,
    Equiv.prodComm_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The order on the two slots is the one used in flat. -/
def zone (p : I → Sq A) (x y : I) := p x ⊗ₖ (p y)ᵀ

def reading [Fintype A] (p : I → Sq A) (T : Sq (A × A)) : Sq I :=
  Matrix.of fun x y => (zone p x y * T).trace

variable [Fintype I] [Nonempty I] {p : I → Sq A}

def ClassicalTable (k : Subfield ℂ) (Γ : Menu) (n : ℕ) (M : Sq I) : Prop :=
  ∀ r s, Draw k Γ (Bundle.atom I n r ⊙ₕ Bundle.atom I n s)
    (fun z => M z.1 z.2)

variable {M N : Sq I}

theorem ClassicalTable.transpose (h : ClassicalTable k Γ n M) :
    ClassicalTable k Γ n Mᵀ := fun r s => .perm (.comm _ _) (h s r)

theorem ClassicalTable.mul (h : ClassicalTable k Γ n M) (g : ClassicalTable k Γ n N) :
    ClassicalTable k Γ n (M * N) := fun r s =>
  Draw.join (i := label I n) (h r false) (g true s)

namespace Labels

variable (h : Labels k Γ n a p)
include h

theorem dualControl (s) : Draw k Γ (Bundle.atom I n s ⊙ₕ ends a.dual)
    (fun z => (p z.1)ᵀ z.2.1 z.2.2) := by
  unfold ends
  rw [Bundle.dual_dual]
  exact .perm (.prod (.refl _) (.comm _ _)) (h.controlDraw s)

theorem readZone (r s) :
    Draw k Γ ((Bundle.atom I n r ⊙ₕ Bundle.atom I n s) ⊙ₕ ends (ends a))
      (fun z => zone p z.1.1 z.1.2 z.2.1 z.2.2) := by
  have e := Draw.interchange (Draw.pair (h.controlDraw r) (h.dualControl s))
  let t := (Bundle.Perm.assoc a a.dual (a.dual ⊙ₕ a.dual.dual)).trans
    ((Bundle.Perm.prod (.refl a) (((Bundle.Perm.assoc a.dual a.dual a.dual.dual).symm.trans
      (.prod (.comm a.dual a.dual) (.refl _))).trans (.assoc _ _ _))).trans
      (.symm (.assoc _ _ _)))
  exact .perm (.prod (.refl _) t) e

theorem readClassical [Fintype A] {T : Sq (A × A)} (ht : Has k Γ (ends a) T) :
    ClassicalTable k Γ n (reading p T) := by
  intro r s
  have he := Draw.closeMap (b := ends a) (a := Bundle.atom I n r ⊙ₕ Bundle.atom I n s)
    (P := fun z : I × I => zone p z.1 z.2) (T := T) (h.readZone r s) ht
  exact he

theorem row (hm : ClassicalTable k Γ n M) (i : I) :
    Draw k Γ (label I n) (M i) := by
  apply Draw.without_change (Draw.applyLeft (a := label I n) (h.pinDraw false i) (hm true true))
  intro j
  simp

/-- Ternary equality as a map from a classical variable to its diagonal. -/
def diagMap (I : Type) [DecidableEq I] : Matrix (I × I) I ℂ :=
  Matrix.of fun z i => if z.1 = z.2 ∧ z.1 = i then 1 else 0

theorem diagGate [DecidableEq I] :
    HasMap k Γ (ends (label I n)) (label I n) (diagMap I) := by
  apply Draw.without_change (Draw.perm (.symm (.assoc _ _ _)) (h.copyDraw true false false))
  intro z
  by_cases hu : z.1.1 = z.1.2 <;> by_cases hv : z.1.1 = z.2 <;> simp [diagMap,hu,hv]

theorem rowDiag [DecidableEq I] (hm : ClassicalTable k Γ n M) (i : I) :
    Has k Γ (label I n) (diagonal (M i)) := by
  apply Draw.without_change (Draw.applyRight (a := label I n) h.diagGate (h.row hm i))
  rintro ⟨j,l⟩
  by_cases hh : j = l <;> simp [diagMap,hh]

theorem pairDiag [DecidableEq I] (hm : ClassicalTable k Γ n M) :
    Has k Γ (label I n ⊙ₕ label I n) (diagonal (flat M)) := by
  have e := Draw.applyRight (a := label I n ⊙ₕ label I n)
    (Draw.tensorMap h.diagGate h.diagGate) (hm true true)
  apply Draw.without_change (Draw.interchange e)
  rintro ⟨⟨i,j⟩,⟨l,m⟩⟩
  by_cases hi : i = l <;> by_cases hj : j = m <;>
    simp [Fintype.sum_prod_type,kronecker,diagMap,hi,hj,flat]
end Labels
end Holant

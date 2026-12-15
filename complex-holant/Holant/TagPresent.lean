import Holant.TagBlocks

/-!
# Five simultaneous observations for the reversed test
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical Reversed Jets

variable {A D I : Type} {V : I → Type} {a : Bundle A} {d : Bundle D}
    {k k' : Subfield ℂ} {Γ Δ : Menu} {p : TagMap} {g : Change}
    [Fintype A] [DecidableEq A] [Fintype D]
    [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)]
    {c : Cuts D V} {E : ∀ t, Matrix D (V t) ℂ}
    {P C : Sq A} {M : Pattern.ProductMap A} {F G : A → Sq D}

theorem Models.present (h : Models k Γ p Δ g) (r : AlignedCuts d c E g)
    (hp : ConeMap k' Δ a a P) (hm : ConeMap k' Δ a (a ⊙ₕ a) M)
    (hc : ConeMap k' Δ a a.dual C) (hf : ConeFamily k' Δ a.dual d F)
    (hg : ConeFamily k' Δ a.dual d G) :
    Limit k Γ (p.lower a) (p.lower d) c P M C (blocksOf E F) (blocksOf E G) := by
  obtain ⟨U,W,e,l,s⟩ := r
  obtain ⟨X,hX,f⟩ := h.family hf
  obtain ⟨Y,hY,b⟩ := h.family hg
  have t := h.map hm
  rw [TagMap.pair,Bundle.dual_pair,Change.matrix,← kroneckerMap_transpose] at t
  have u := h.map hc
  rw [TagMap.dual,Bundle.dual_dual] at u
  refine exact_presentation (mul_eq_one_comm.mp (g.cancel a)) e (h.map hp) t u hX hY ?_ ?_
  · intro i j
    rw [blocksOf,restrictGate,f,Cuts.block,← l j,← s j]
    simp only [Matrix.mul_assoc]
  · intro i j
    rw [blocksOf,restrictGate,b,Cuts.block,← l j,← s j]
    simp only [Matrix.mul_assoc]

abbrev Five (A D : Type) := Sq A × Pattern.ProductMap A × Sq A × (A → Sq D) × (A → Sq D)

def fiveCells := sideBySide (matrixCells (A := A) (B := A))
  (sideBySide (matrixCells (A := A) (B := A × A))
  (sideBySide (matrixCells (A := A) (B := A))
  (sideBySide (labelCells (A := A) (D := D)) (labelCells (A := A) (D := D)))))

def observe (E : ∀ t, Matrix D (V t) ℂ) (z : Five A D) : Pattern.Visible A (Fields A V) → ℂ :=
  Pattern.record z.1 z.2.1 z.2.2.1
    (fields (blocksOf E z.2.2.2.1) (blocksOf E z.2.2.2.2))

omit [Fintype A] [DecidableEq A] [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)] in
theorem poly_observe (E : ∀ t, Matrix D (V t) ℂ) :
    Residual.PolynomialMap (fiveCells (A := A) (D := D)) id (observe E) := by
  let c := fiveCells (A := A) (D := D)
  have f (i : A) : PolyMatrix c (fun y : Five A D => y.2.2.2.1 i) :=
    fun r s => PolyFn.var c (.inr (.inr (.inr (.inl (i,r,s)))))
  have b (i : A) : PolyMatrix c (fun y : Five A D => y.2.2.2.2 i) :=
    fun r s => PolyFn.var c (.inr (.inr (.inr (.inr (i,r,s)))))
  rintro (i|⟨j,l,m⟩|i|⟨(_|_),i,u,r,s⟩)
  · exact PolyFn.var c (.inl i)
  · exact PolyFn.var c (.inr (.inl (l,j,m)))
  · exact PolyFn.var c (.inr (.inr (.inl i)))
  · exact ((PolyMatrix.const c (E u)ᴴ).mul (b i)).mul (.const _ (E u)) r s
  · exact ((PolyMatrix.const c (E u)ᴴ).mul (f i)).mul (.const _ (E u)) r s

end Holant.Replica

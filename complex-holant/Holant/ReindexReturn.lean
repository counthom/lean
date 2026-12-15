import Holant.ReindexLimit

/-! # A return at a given slot survives an arbitrary numbering of the edges -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network
variable {E F X : Type} [Fintype E] [Fintype F] [Fintype X] {W : E → Tower.Port}
    {U : F → Tower.Port} {G : X → Ports E} (e : E ≃ F)

theorem detect_one {z : State W G} (i : X) (j : (G i).I) (r : Returns z i j ())
    (L : Sq (rowSpace W G i j)) (a : L * rowAt (tensor z i) j = 0) : L = 0 := by
  apply r.separate
  rintro ⟨⟨t,_⟩,_⟩
  cases t
  exact a

theorem missing_one {z : State W G} (i : X) (j : (G i).I) (L : Sq (rowSpace W G i j))
    (h : ∀ t, L * (words z i).rows j () t = 0) : L * rowAt (tensor z i) j = 0 := by
  by_cases a : tensor z i ≠ 0
  · exact h ⟨⟨(),a⟩,rfl⟩
  rw [not_ne_iff.mp a]
  exact Matrix.mul_zero _

def Detectable (z : State W G) (i : X) (j : (G i).I) : Prop :=
  ∀ y : State W G, Limit z y → ∀ L : Sq (rowSpace W G i j), L * rowAt (tensor y i) j = 0 → L = 0

theorem detectable {z : State W G} (i : X) (j : (G i).I) (r : Returns z i j ()) :
    Detectable z i j := fun _ u => detect_one i j (r.transport u)

theorem return_if {R : E → Edge} {N : X → Node R} {z : Data R N} (a : BalancedList (catalogue z))
    (i : X) (j : (N i).I) (s : (edgeAt N i j).I)
    (h : ∀ L, Faces.Missing z ⟨i,j⟩ s L → L = 0) : Returns z i j s :=
  returns_of_support a (supported_of_separation _ h)

theorem detected {z : State W G} (i : X) (j : (G i).I) (h : Detectable z i j) :
    Returns z i j () := by
  obtain ⟨y,u,b⟩ := minimum z
  apply Returns.lift _ u
  exact return_if (z := y) b i j () fun L v => h y u L (missing_one (z := y) i j L v)

theorem renumbered {x : State U (reindex e G)} (i : X) (j : (G i).I)
    (r : Detectable (back e x) i j) : Detectable x i j := by
  intro y u L v
  apply r (back e y) (back_limit (G := G) (U := U) e u) L
  rw [back,tensor_pack]
  exact v

theorem rename_return (h : W = U ∘ e) (x : State W G) (i : X) (j : (G i).I)
    (r : Returns x i j ()) :
    Returns (renameState (U := U) (G := G) e h x) i j () := by
  subst W
  exact detected (z := renameState (U := U) (G := G) e rfl x) i j
    (renumbered (G := G) (U := U) e i j (by rw [back_rename]; exact detectable i j r))

end Holant.Layout.Compression

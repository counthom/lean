import Holant.RealizeTags
import Holant.ChartTest

/-!
# Supported square tests at simultaneous tagged limits
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical

variable {A B : Type} {a : Bundle A} {b : Bundle B} {k k' : Subfield ℂ}
  {Γ Δ Λ : Menu} {p : TagMap} {g : Change} {v : Values Λ} {T T' : Change → Prop}

/-- At each approximating point there is one interpretation for the
whole menu. The condition tracks how this choice acts on the sectors. -/
def TagLimit (k : Subfield ℂ) (Γ : Menu) (p : TagMap) (Λ : Menu) (v : Values Λ)
    (T : Change → Prop) : Prop :=
  v ∈ zClosure (coords Λ) {w | ∃ g, Models k Γ p (changed Λ w) g ∧ T g}

theorem TagLimit.weaken (h : TagLimit k Γ p Λ v T) (e : ∀ g, T g → T' g) :
    TagLimit k Γ p Λ v T' :=
  zClosure_mono (by rintro w ⟨g,f,r⟩; exact ⟨g,f,e g r⟩) h

theorem Models.map [Fintype A] [Fintype B] (h : Models k Γ p Δ g)
    {M : Matrix A B ℂ} (e : ConeMap k' Δ a b M) :
    ConeMap k Γ (p.lower a) (p.lower b) (g.matrix a * M * (g.matrix b.dual)ᵀ) := by
  have u := h.cone e
  rw [g.mat,TagMap.pair,TagMap.dual] at u
  exact u

section
variable {U V W : Type*} {I J K : Type} {u : U → I → ℂ} {c : V → J → ℂ} {d : W → K → ℂ}
  {P : U → V → Prop} {R : U → W → Prop} {x : U} {y : V}

theorem Sample.map (h : Sample u c P x y) (G : V → W)
    (g : Residual.PolynomialMap c d G) (r : ∀ z t, P z t → R z (G t)) :
    Sample u d R x (G y) := by
  refine zClosure_map (F := G) g h ?_
  rintro _ ⟨F,hF,rfl,hP⟩
  exact mem_zClosure ⟨fun z => G (F z),poly_compose hF g,rfl,fun z => r z _ (hP z)⟩

end

def matrixCells (M : Matrix A B ℂ) (i : A × B) := M i.1 i.2

theorem ConeMap.sample {M : Matrix A B ℂ} (h : ConeMap k (changed Λ v) a b M) :
    Sample (coords Λ) matrixCells (fun z => ConeMap k (changed Λ z) a b) v M :=
  (InCone.sample h).map (fun y => of fun i j => y (i,j))
    (fun i => PolyFn.var id i) (fun _ _ h => h)

variable [Fintype A] [DecidableEq A]

theorem Models.joint (h : Models k Γ p Δ g)
    {P : Sq A} {M : Sq (A × A)} (hp : ConeMap k' Δ a a P)
    (hm : ConeMap k' Δ (a ⊙ₕ a) (a ⊙ₕ a) M) :
    JointLimit k Γ (p.lower a) P M := by
  have e := h.map hm
  rw [TagMap.pair,Change.matrix,Bundle.dual_pair,Change.matrix,← kroneckerMap_transpose] at e
  exact JointLimit.exact_presentation (mul_eq_one_comm.mp (g.cancel a)) (h.map hp) e

theorem TagLimit.joint (h : TagLimit k Γ p Λ v T)
    {P : Sq A} {M : Sq (A × A)} (hp : ConeMap k' (changed Λ v) a a P)
    (hm : ConeMap k' (changed Λ v) (a ⊙ₕ a) (a ⊙ₕ a) M) :
    JointLimit k Γ (p.lower a) P M := by
  refine (hp.sample.pair hm.sample).visit h (fun t => Joint.both t.1 t.2) ?_ ?_
  · rintro (i|i) <;> exact PolyFn.var _ _
  rintro _ ⟨g,m,_⟩ _ ⟨f,e⟩
  exact m.joint f e

theorem TagLimit.square [IsAlgClosed k] [ConjField k] (h : TagLimit k Γ p Λ v T)
    (hq : NoQ k Γ) (hg : Γ.over k) (a : Bundle A) : SquareTest k' (changed Λ v) a :=
  hq.square_test (a := p.lower a) hg (fun _ _ => h.joint)

end Holant.Replica

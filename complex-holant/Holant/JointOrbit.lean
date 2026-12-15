import Holant.SupportedDelta
import Holant.ProjectJets

/-!
# The joint orbit closure in test (H)

Only the two visible gates use limit coordinates. An arbitrary
simultaneous change of basis is quantified before taking closure.
It is enough to require the idempotent equation after taking the limit.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Words Replica

namespace Joint
open Jets

abbrev Pair (A : Type) := Slots A ((A × A) × (A × A))
abbrev Witness (A : Type) := (A × A) ⊕ (A × A)
abbrev Data (A : Type) := Witness A ⊕ Pair A

variable {A : Type} {k : Subfield ℂ} {Γ : Menu} {a : Bundle A}

def both (P : Sq A) (M : Sq (A × A)) : Pair A → ℂ := Sum.elim (flat P) (flat M)
def second (x : Pair A → ℂ) : Sq (A × A) := square (x ∘ Sum.inr)
def basis (z : Data A → ℂ) : Sq A := square (fun i => z (.inl (.inl i)))
def dual (z : Data A → ℂ) : Sq A := square (fun i => z (.inl (.inr i)))
def first (z : Data A → ℂ) : Sq A := block (erase z)
def gate (z : Data A → ℂ) : Sq (A × A) := second (erase z)

theorem poly_square {U I : Type} {c : U → I → ℂ} {H : U → Sq A}
    (h : Residual.PolynomialMap c entries H) :
    Residual.PolynomialMap c entries (fun u => H u ⊗ₖ H u) :=
  fun i => PolyFn.mul (h (i.1.1,i.2.1)) (h (i.1.2,i.2.2))

theorem poly_basis (A : Type) : Residual.PolynomialMap id entries (basis (A := A)) :=
  fun i => PolyFn.var (id : (Data A → ℂ) → _) (.inl (.inl i))

theorem poly_dual (A : Type) : Residual.PolynomialMap id entries (dual (A := A)) :=
  fun i => PolyFn.var (id : (Data A → ℂ) → _) (.inl (.inr i))

theorem poly_first (A : Type) : Residual.PolynomialMap id entries (first (A := A)) :=
  fun i => PolyFn.var (id : (Data A → ℂ) → _) (.inr (.inl i))

theorem poly_gate (A : Type) : Residual.PolynomialMap id entries (gate (A := A)) :=
  fun i => PolyFn.var (id : (Data A → ℂ) → _) (.inr (.inr i))

theorem closed {U I : Type} {c : U → I → ℂ} {H : U → Sq A} {S : Set U} {x : U}
    (h : Residual.PolynomialMap c entries H) (hx : x ∈ zClosure c S)
    (ht : ∀ u ∈ S, ConeMap k Γ a a (H u)) : ConeMap k Γ a a (H x) := by
  apply ConeMap.closed (S := H '' S)
  · rintro _ ⟨u,hu,rfl⟩
    exact ht u hu
  exact zClosure_map (F := H) h hx fun u hu => mem_zClosure (Set.mem_image_of_mem _ hu)

variable [Fintype A] [DecidableEq A]

def source (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : Set (Data A → ℂ) :=
  {z | dual z * basis z = 1 ∧
    ConeMap k Γ a a (dual z * first z * basis z) ∧
    ConeMap k Γ (a ⊙ₕ a) (a ⊙ₕ a) ((dual z ⊗ₖ dual z)*gate z*(basis z ⊗ₖ basis z))}

theorem source_closed : zClosure id (source k Γ a) ⊆ source k Γ a := by
  intro z hz
  constructor
  · ext i j
    have hp : PolyFn id (fun z : Data A → ℂ => (dual z * basis z) i j) :=
      poly_mul (poly_dual A) (poly_basis A) (i,j)
    exact hp.equal (PolyFn.const _ ((1 : Sq A) i j)) hz fun w hw => congrArg (fun M => M i j) hw.1
  constructor
  · apply closed (H := fun w : Data A → ℂ => dual w * first w * basis w) _ hz
    · exact fun _ hw => hw.2.1
    exact poly_mul (poly_mul (poly_dual A) (poly_first A)) (poly_basis A)
  apply closed (H := fun w : Data A → ℂ =>
    (dual w ⊗ₖ dual w)*gate w*(basis w ⊗ₖ basis w)) _ hz
  · exact fun _ hw => hw.2.2
  exact poly_mul (poly_mul (poly_square (poly_dual A)) (poly_gate A)) (poly_square (poly_basis A))

theorem source_powers (z) (hz : z ∈ source k Γ a) (n : ℕ) :
    Sum.elim (z ∘ Sum.inl) (attach (erase z) (block (erase z) ^ (n+1))) ∈ source k Γ a := by
  refine ⟨hz.1,?_,hz.2.2⟩
  have h := hz.2.1.pow n
  rw [Interaction.pow_sim (mul_eq_one_comm.mp hz.1)] at h
  exact h

end Joint

def JointLimit {A : Type} [Fintype A] [DecidableEq A] (k : Subfield ℂ) (Γ : Menu) (a : Bundle A)
    (P : Sq A) (M : Sq (A × A)) :=
  Joint.both P M ∈ zClosure id (Jets.erase '' Joint.source k Γ a)

namespace JointLimit
open Joint Jets

variable {A : Type} [Fintype A] [DecidableEq A] {k : Subfield ℂ} {Γ : Menu} {a : Bundle A}
  {P : Sq A} {M : Sq (A × A)}

theorem exact_presentation {U R : Sq A} (h : R*U = 1)
    (hp : ConeMap k Γ a a (R*P*U))
    (hm : ConeMap k Γ (a ⊙ₕ a) (a ⊙ₕ a) ((R ⊗ₖ R)*M*(U ⊗ₖ U))) :
    JointLimit k Γ a P M := by
  let z : Data A → ℂ := Sum.elim (Sum.elim (flat U) (flat R)) (both P M)
  exact mem_zClosure (S := erase '' source k Γ a) ⟨z,⟨h,hp,hm⟩,rfl⟩

theorem projected (h : JointLimit k Γ a P M) (he : IsIdempotentElem P) :
    both P M ∈ zClosure id (erase '' {z ∈ source k Γ a | IsIdempotentElem (first z)}) := by
  refine zClosure_mono (Set.image_mono ?_) (project source_powers h he)
  exact fun z hz => ⟨source_closed hz.1,hz.2⟩

end JointLimit
end Holant

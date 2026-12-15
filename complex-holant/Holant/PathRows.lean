import Holant.WordPairing
import Holant.ResidualWireProducts

/-!
# Joining a string with one vertex

The spectator bundle is one extra slot. Its internal structure may
depend on all earlier choices. The two alphabets remain independent.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {P A D Z T J : Type} {V : J → Type} {z : Bundle Z} {t : Bundle T}
  {p : Bundle P} {a : Bundle A} {d : Bundle D} {v : ∀ j, Bundle (V j)}
  {k : Subfield ℂ} {Γ : Menu}

def front (a : Bundle A) (v : ∀ j, Bundle (V j)) : ∀ i, Bundle (Join.At A V i)
  | none => a
  | some j => v j

variable [Fintype J]

def Packing.front (a : Bundle A) (q : Packing v) : Packing (Layout.front a v) where
  ι := A × q.ι
  slots := a ⊙ₕ q.slots
  place := Equiv.piOptionEquivProd.trans ((Equiv.refl _).prodCongr q.place)
  law := by
    intro X f
    rw [Fintype.sum_option]
    exact congrArg (marks a (fun x => f x none) + ·) (q.law (fun x j => f x (some j)))

variable [Fintype D]

theorem Rows.attach {M : Z → Matrix (P × A) D ℂ} {f : T → Matrix D (∀ j, V j) ℂ}
    (h : Slices k Γ z ((p ⊙ₕ a) ⊙ₕ d.dual) (fun u x => M u x.1 x.2))
    (l : Rows k Γ t d v f) :
    Rows k Γ (z ⊙ₕ t) p (front a v) (fun r => Join.row (M r.1 * f r.2)) := by
  obtain ⟨q,g⟩ := l
  let e := (Bundle.Perm.assoc z (p ⊙ₕ a) d.dual).symm
  let r := ((Bundle.Perm.assoc t d q.slots).symm.trans
    ((Bundle.Perm.comm t d).prod (.refl _))).trans (.assoc _ _ _)
  have joined := (InCone.perm h e).join (InCone.perm g r)
  refine ⟨q.front a,(joined.interchange.perm (.prod (.refl _) (.assoc _ _ _))).same ?_⟩
  intro u
  rfl

variable {B C : Type} {U : J → Type} [Fintype B] [Fintype C] [∀ j, Fintype (U j)]

def frontMatrix (E : Matrix A B ℂ) (L : ∀ j, Matrix (V j) (U j) ℂ) :
    ∀ i, Matrix (Join.At A V i) (Join.At B U i) ℂ
  | none => E
  | some j => L j

omit [Fintype B] [Fintype C] [Fintype J] [∀ j, Fintype (U j)] in
theorem frame_front [Fintype A] [∀ j, Fintype (V j)] {E : Matrix A B ℂ} {L : ∀ j, Matrix (V j) (U j) ℂ}
    (h : Frame E) (g : ∀ j, Frame (L j)) : ∀ i, Frame (frontMatrix E L i)
  | none => h
  | some j => g j

variable [DecidableEq J]

theorem row_frames (H : Matrix P C ℂ) (E : Matrix A B ℂ) (L : ∀ j, Matrix (V j) (U j) ℂ)
    (M : Matrix (C × B) (∀ j, U j) ℂ) :
    Join.row ((H ⊗ₖ E) * M * (across L)ᵀ) =
      H * Join.row M * (across (frontMatrix E L))ᵀ := by
  ext i x
  simp only [Join.row,of_apply,mul_apply,transpose_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    Finset.sum_mul]
  let e : (∀ j, Join.At B U j) ≃ B × (∀ j, U j) := Equiv.piOptionEquivProd
  rw [← Equiv.sum_comp e.symm (fun y => ∑ l, H i l * M (l,y none) (Join.rest y) *
    across (frontMatrix E L) x y)]
  simp only [Fintype.sum_prod_type,across,of_apply,Fintype.prod_option]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  change H i l * E (x none) b * M (l,b) u * _ =
    H i l * M (l,b) u * (E (x none) b * ∏ j, L j (x (some j)) (u j))
  simp only [Join.rest]
  ring

end Holant.Layout

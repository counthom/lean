import Holant.OpenCut

/-!
# Realizing the compression of an idempotent by a minimum rank diagram

A rank factorization of the minimum rank matrix is used only in the proof.
Neither matrix in this factorization needs to be over the coefficient field.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
  [DecidableEq A] [DecidableEq B] [DecidableEq W]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {J : Matrix A B ℂ} {L : Matrix B A ℂ}
  {X Y P : Sq A}

def compressions (k : Subfield ℂ) (Γ : Menu) (a : Bundle A)
    (S : Matrix A W ℂ) (T : Matrix W A ℂ) : Set (Sq W) :=
  {M | IsUnit M ∧ ∃ Y, Has k Γ a Y ∧ M = T*Y*S}

theorem compressed_lift {S : Matrix A W ℂ} {T : Matrix W A ℂ} (hx : Has k Γ a X)
    (hX : X = S*T) (hp : T*P*S ∈ Words.cone (compressions k Γ a S T))
    (ho : Over k (X*P*X)) : Admits k Γ a a (X*P*X) := by
  let D := compressions k Γ a S T
  have hd : ∀ M ∈ D, ∀ N ∈ D, M*N ∈ D := by
    rintro _ ⟨hu,Y,hy,rfl⟩ _ ⟨hv,Z,hz,rfl⟩
    exact ⟨hu.mul hv,_,HasMap.mul (HasMap.mul hy hx) hz,by simp only [hX,Matrix.mul_assoc]⟩
  have hi : ∀ M ∈ D, IsUnit M := fun _ h => h.1
  have hh : ∀ M ∈ D, ∃ Y, Has k Γ a Y ∧ M = T*Y*S := fun _ h => h.2
  have hl : ∀ M ∈ D, ∃ Y, Has k Γ a Y ∧ Y*S = S*M := by
    rintro _ ⟨_,Y,hy,rfl⟩
    exact ⟨_,HasMap.mul hx hy,by simp only [hX,Matrix.mul_assoc]⟩
  have he : X*P*X = S*(T*P*S)*T := by simp only [hX,Matrix.mul_assoc]
  rw [he] at ho ⊢
  exact Words.lift_cone hd hi (Words.uniform_compression S T hh hi)
    hl (hX ▸ hx) hp ho

variable [Nonempty B]

theorem ConeMap.sandwich (h : ConeMap k Γ a a (J*L))
    (hg : Γ.over k) (hj : Over k J) (hl : Over k L)
    (hx : Has k Γ a X) (hu : IsUnit (L*X*J))
    (hmin : ∀ Y, Has k Γ a Y → IsUnit (L*Y*J) → X.rank ≤ Y.rank) :
    Admits k Γ a a (X*(J*L)*X) := by
  obtain ⟨S,T,hX⟩ := rank_decompose X
  have ho : IsUnit (L*X*(J*L)*(X*J)) := by
    convert hu.mul hu using 1
    simp only [Matrix.mul_assoc]
  have hr := h.restrict ho ho
  have hh := HasMap.over hx hg
  refine compressed_lift hx hX (Words.restrict_closure hr ?_) ((hh.mul (hj.mul hl)).mul hh)
  rintro Y ⟨hy,hv,_⟩
  refine ⟨unit_of_rank ?_,Y,hy,rfl⟩
  rw [Fintype.card_fin]
  have he := hmin _ (HasMap.mul (HasMap.mul hx hy) hx)
    (by simpa only [Matrix.mul_assoc] using hv)
  have he' : X*Y*X = S*(T*Y*S)*T := by simp only [hX, Matrix.mul_assoc]
  rw [he'] at he
  exact he.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

omit [DecidableEq A] in
theorem ConeMap.auxiliary (h : ConeMap k Γ a a (J*L)) (he : L*J = 1)
    (hu : IsUnit (L*X*J)) :
    ∃ Z, Has k Γ a Z ∧ IsUnit (L*X*Z*X*J) ∧ IsUnit (L*X*Z*J) := by
  have hf : IsUnit (L*X*(J*L)*(X*J)) := by
    convert hu.mul hu using 1
    simp only [Matrix.mul_assoc]
  have hg : IsUnit (L*X*(J*L)*J) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc J,he,Matrix.mul_one]
    exact hu
  obtain ⟨Z,hz,ht,hv⟩ := Words.cone_nonempty (h.restrict hf hg)
  exact ⟨Z,hz,by rw [Matrix.mul_assoc _ X J]; exact ht,hv⟩

end Holant.Replica

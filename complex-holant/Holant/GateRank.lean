import Holant.StructuralClassification
import Holant.TagHistory

/-!
# The rank test for a two-wire obstruction

Rows are pairs of indices of the first bundle and columns are pairs of
indices of the second bundle. The dimensions may be different.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} {k : Subfield ℂ} {Γ Λ : Menu}

def gateFlattening (H : Sq (A × B)) : Matrix (A × A) (B × B) ℂ :=
  Matrix.of fun i j => H (i.1,j.1) (i.2,j.2)

theorem gate_rank [Fintype B] (H : Sq (A × B)) :
    1 < (gateFlattening H).rank ↔ ¬ Factors (A := A) (B := B) (R := ℂ) H := by
  constructor
  · rintro b ⟨L,M,h⟩
    have e : gateFlattening H =
        vecMulVec (fun i : A × A => L i.1 i.2) (fun j : B × B => M j.1 j.2) :=
      Matrix.ext fun i j => h i.1 j.1 i.2 j.2
    rw [e] at b
    exact b.not_ge (rank_vecMulVec_le _ _)
  change ¬Factors (A := A) (B := B) (R := ℂ) (fun i j => H i j) → _
  rw [factors_iff_minorLaw]
  intro h
  unfold MinorLaw at h
  push Not at h
  obtain ⟨i,l,j,k,p,r,q,s,t⟩ := h
  let row : Fin 2 → A × A := ![(i,j),(p,q)]
  let col : Fin 2 → B × B := ![(l,k),(r,s)]
  let M := (gateFlattening H).submatrix row col
  have b : IsUnit M := by
    rw [isUnit_iff_isUnit_det,det_fin_two,isUnit_iff_ne_zero]
    exact sub_ne_zero.mpr t
  apply lt_of_lt_of_le _ (rank_submatrix_le (gateFlattening H) row col)
  change 1 < M.rank
  rw [rank_of_isUnit M b,Fintype.card_fin]
  decide

theorem Reach.gate {a : Bundle A} {b : Bundle B} {H : Sq (A × B)}
    (h : Reach k Λ Γ) (v : Has k Γ (a ⊙ₕ b) H) :
    ∃ σ : Equiv.Perm ℕ, FreshReach k Λ
      [arrow (a.rename σ ⊙ₕ b.rename σ) (a.rename σ ⊙ₕ b.rename σ) H] := by
  have t : Reach k Λ [arrow (a ⊙ₕ b) (a ⊙ₕ b) H] := by
    refine h.wire ?_
    intro z m
    obtain rfl := List.mem_singleton.mp m
    exact v
  obtain ⟨σ,r⟩ := t.freshen
  refine ⟨σ,?_⟩
  simpa only [Menu.retag,List.map_cons,List.map_nil,Table.retag_arrow,Bundle.rename] using r

/-- A derivation with globally fresh tags ending at a single named output. -/
def RankObstruction (k : Subfield ℂ) (Λ : Menu) : Prop :=
  ∃ (A B : Type) (_ : Fintype B) (a : Bundle A) (b : Bundle B) (H : Sq (A × B)),
    FreshReach k Λ [arrow (a ⊙ₕ b) (a ⊙ₕ b) H] ∧ H.PosDef ∧ 1 < (gateFlattening H).rank

theorem rank_obstruction : RankObstruction k Λ ↔ Obstruction k Λ := by
  constructor
  · rintro ⟨A,B,f,a,b,H,h,u,r⟩
    exact ⟨_,h.reach,A,B,a,b,H,Has.named List.mem_cons_self,u,(gate_rank H).mp r⟩
  rintro ⟨Γ,h,A,B,a,b,H,v,u,f⟩
  let _ := @Fintype.ofFinite B b.finite
  obtain ⟨σ,t⟩ := h.gate v
  exact ⟨A,B,inferInstance,a.rename σ,b.rename σ,H,t,u,(gate_rank H).mpr f⟩

end Holant

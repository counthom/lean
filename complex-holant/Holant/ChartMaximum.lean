import Holant.ChartPassage

/-!
# Maximizing a family of projections over all compatible passages

Two members are separated when the round trip is singular. No
orthogonality of their ranges in a Hermitian metric is required.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica
variable {Γ Δ Ω : Menu} {k : Subfield ℂ}
    {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {a : Bundle A} {b : Bundle B} {p q : Port}
namespace Retraction
variable {n : ℕ}

def Apart (c : Fin n → Retraction k Γ a B) :=
  ∀ i j, i ≠ j → (c i).test (c j).image = 0

def Maximal (c : Fin n → Retraction k Γ a B) :=
  Apart c ∧ ∀ {Δ m} (d : Fin m → Retraction k Δ a B), Passage k Γ Δ → Apart d → m ≤ n

omit [DecidableEq A] in
theorem Apart.bound {c : Fin n → Retraction k Γ a B} (h : Apart c) :
    n ≤ (Nat.choose (Fintype.card A) (Fintype.card B)) ^ 2 := by
  rw [← Fintype.card_fin n]
  exact Overlap.size (fun i => (c i).R) (fun i => (c i).T) (fun i => (c i).left)
    (fun i j e => ((c i).formula (c j)).symm.trans (h i j e))

omit [DecidableEq A] in
theorem maximize (hg : Γ.over k) (a : Bundle A) (B : Type) [Fintype B] [DecidableEq B] :
    ∃ (Δ : Menu) (n : ℕ) (c : Fin n → Retraction k Δ a B), Passage k Γ Δ ∧ Maximal c := by
  let S := {n : ℕ | ∃ (Δ : Menu) (c : Fin n → Retraction k Δ a B), Passage k Γ Δ ∧ Apart c}
  have f : S.Finite := (Set.finite_Iic ((Nat.choose (Fintype.card A) (Fintype.card B)) ^ 2)).subset (by
    rintro n ⟨_,_,_,h⟩
    exact h.bound)
  have z : 0 ∈ S := ⟨Γ,Fin.elim0,.enlarge (.start hg),fun i => Fin.elim0 i⟩
  obtain ⟨n,⟨Δ,c,t,h⟩,u⟩ := Set.exists_max_image S id f ⟨0,z⟩
  exact ⟨Δ,n,c,t,h,fun {_ _} d e g => u _ ⟨_,d,t.trans e,g⟩⟩

omit [DecidableEq A] in
theorem Maximal.move {c : Fin n → Retraction k Γ a B} (h : Maximal c) (e : Passage k Γ Δ) :
    ∃ d : Fin n → Retraction k Δ a B, Maximal d ∧ ∀ i, (d i).wire = (c i).wire := by
  obtain ⟨v,hv,m⟩ := e.limit
  choose d u using fun i => (c i).move e hv m
  exact ⟨d,⟨fun i j p => ((u i).test (u j) hv).trans (h.1 i j p),
    fun {_ _} z w l => h.2 z (e.trans w) l⟩,fun i => (u i).same⟩

omit [DecidableEq A] in
theorem Maximal.covers {c : Fin n → Retraction k Γ a B} (h : Maximal c) (hg : Γ.over k)
    (d : Retraction k Γ a B) : ∃ i, (c i).test d.image ≠ 0 := by
  by_contra! u
  have g : Apart (Fin.cons d c : Fin (n+1) → Retraction k Γ a B) := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun a => (a rfl).elim
    · intro _
      rw [Fin.cons_zero,Fin.cons_succ,swap,u]
    · intro _
      rw [Fin.cons_zero,Fin.cons_succ,u]
    intro b
    rw [Fin.cons_succ,Fin.cons_succ]
    exact h.1 _ _ (fun t => b (congrArg Fin.succ t))
  exact Nat.not_succ_le_self n (h.2 _ (.enlarge (.start hg)) g)

end Retraction
end Holant.Tower

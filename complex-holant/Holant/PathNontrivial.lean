import Holant.PathIso

/-! # A nontrivial simple algebra has two noncommuting elements -/

open Matrix
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual Measurement

variable {P : Type} [Fintype P] [DecidableEq P] {H K : Actions P}

theorem Simple.large (h : Simple H) (k : Simple K) (e : ∀ X, H X → K X) (n : 2 ≤ degree H) :
    2 ≤ degree K := by
  have he := Submodule.finrank_mono (Submodule.span_mono (R := ℂ)
    (show {X | H X} ⊆ {X | K X} from fun _ => e _))
  rw [h.square,k.square] at he
  exact n.trans ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp he)

theorem Simple.noncomm (h : Simple H) (n : 2 ≤ degree H)
    (e : ∀ X Y, H X → H Y → X * Y = Y * X) : False := by
  obtain ⟨A,u,d,m,T,r⟩ := h
  rw [degree_eq r] at n
  let : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp n
  obtain ⟨i,j,hij⟩ := exists_pair_ne A
  let X : Sq A := single i i 1
  let Y : Sq A := single i j 1
  have h := e (T.repr X) (T.repr Y) ((r.image _).mpr ⟨X,rfl⟩) ((r.image _).mpr ⟨Y,rfl⟩)
  rw [← T.mul,← T.mul] at h
  have he := congrArg (fun M => M i j) (T.injective h)
  simp [X,Y,hij.symm] at he

end Holant.Layout.Path

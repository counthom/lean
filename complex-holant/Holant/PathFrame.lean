import Holant.PathStability

/-! # The factors at every fixed depth have a common tensor frame -/

open Matrix
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual Measurement

variable {P D J : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype J] [DecidableEq J] {B : J → Actions P}

structure Coordinates (B : J → Actions P) where
  dim : J → Type
  [df : ∀ i, Fintype (dim i)]
  [dd : ∀ i, DecidableEq (dim i)]
  [dn : ∀ i, Nonempty (dim i)]
  T : ∀ i, TraceEmbedding (dim i) P
  represents : ∀ i, Realizes (T i) (B i)
  basis : TensorFrame T

attribute [instance] Coordinates.df Coordinates.dd Coordinates.dn

theorem Split.coords (h : Split whole B) : Nonempty (Coordinates B) := by
  choose D e d n T r using h.simple
  have hc : CommutingFactors T :=
    ⟨fun i => (r i).unital,fun i => (r i).adjoint,fun i j ne X Y =>
      h.commute i j ne _ _ (((r i).image _).mpr ⟨X,rfl⟩) (((r j).image _).mpr ⟨Y,rfl⟩)⟩
  have hs : Fintype.card P = ∏ j, Fintype.card (D j) := by
    rw [← degree_whole,← h.size]
    exact Finset.prod_congr rfl fun j _ => degree_eq (r j)
  exact ⟨⟨D,T,r,(hc.tensor_frame hs).some⟩⟩

namespace System

variable {k : Subfield ℂ} {Γ : Menu} [Fintype D] (g : System k Γ D)
    (i : D) (s : g.S i)

theorem commute {n : ℕ} (a b : Fin n → D) (ne : a ≠ b) (X Y : Sq (g.V i s))
    (hx : g.alg i s (List.ofFn a) X) (hy : g.alg i s (List.ofFn b) Y) :
    X * Y = Y * X := by
  induction n with
  | zero => exact (ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append] at hx hy
    by_cases h : trim a = trim b
    · have he : a (Fin.last n) ≠ b (Fin.last n) := by
        intro e
        exact ne ((extend_trim a).symm.trans ((congrArg₂ extend h e).trans (extend_trim b)))
      have hb : g.alg i s (List.ofFn (trim a) ++ [b (Fin.last n)]) Y := by rw [h]; exact hy
      exact (g.branching i s _).commute _ _ he X Y hx hb
    exact ih (trim a) (trim b) h ((g.branching i s _).sub _ _ hx) ((g.branching i s _).sub _ _ hy)

theorem decomposition (x : g.Root) (n : ℕ) :
    Split whole (fun y : g.tree.F x n => g.part x y) where
  simple _ := g.simple _ _ _
  sub _ _ _ := trivial
  commute _ _ h := g.commute x.1 x.2 _ _ (fun e => h (g.tree.separate x n e))
  size := (g.tree.total x n).trans degree_whole.symm

theorem coordinates (x : g.Root) (n : ℕ) :
    Nonempty (Coordinates (fun y : g.tree.F x n => g.part x y)) :=
  (g.decomposition x n).coords

end System
end Holant.Layout.Path

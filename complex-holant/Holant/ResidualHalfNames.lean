import Holant.ResidualRefinement

/-!
# From stabilized half-tree factors to two-sided routes

A local transition transports a finite prefix to the child reached
across the next edge. Compatibility with refinements and stabilization
force the whole infinite tail. Gluing the forward and reverse halves
then gives all shift, reversal and assignment properties of the routes.
-/

namespace Holant.Residual
open Classical Function
noncomputable section

variable {I A E : Type} {N : ℕ}

namespace HalfTrees

variable (T : HalfTrees I E) {i j : I} (x : T.F i N) (e : E) (y : T.F j N)

/-- Finite local correspondences, with existence of compatible lifts.
Neither an equality of infinite words nor an infinite path is assumed. -/
structure Correspondence where
  relates : ∀ k : ℕ, T.F i (N + k + 1) → T.F j (N + k) → Prop
  first : relates 0 (T.extend x 1) y
  keep : ∀ k u v, relates k u v →
    T.label i (N + k + 1) u = Fin.cons (α := fun _ => E) e (T.label j (N + k) v)
  lift : ∀ k u v, relates k u v → ∃ u' v', relates (k + 1) u' v' ∧
    T.truncate i (N + k + 1) u' = u ∧ T.truncate j (N + k) v' = v

variable {T x e y}

theorem Correspondence.extended (g : T.Correspondence x e y) (hs : ∀ n ≥ N, T.fixed n)
    (k : ℕ) : g.relates k (T.extend x (k + 1)) (T.extend y k) := by
  induction k with
  | zero => exact g.first
  | succ k ih =>
    obtain ⟨u, v, huv, hu, hv⟩ := g.lift _ _ _ ih
    have hu' : u = T.extend x (k+1+1) :=
      (hs (N+k+1) (by omega) i).1 (hu.trans (T.extend_step x _).symm)
    have hv' : v = T.extend y (k+1) :=
      (hs (N+k) (Nat.le_add_right _ _) j).1 (hv.trans (T.extend_step y _).symm)
    rwa [hu', hv'] at huv

theorem Correspondence.head (g : T.Correspondence x e y) : T.path x 0 = e := by
  have he := g.keep _ _ _ g.first
  have h := congrFun he 0
  rw [Fin.cons_zero] at h
  exact h

theorem Correspondence.tail (g : T.Correspondence x e y) (hs : ∀ n ≥ N, T.fixed n)
    (k : ℕ) : T.path x (k+1) = T.path y k := by
  let a : Fin (N + (k+1)) := ⟨k, by omega⟩
  have he := congrFun (g.keep _ _ _ (g.extended hs (k+1))) a.succ
  rw [Fin.cons_succ] at he
  exact he

theorem factor_eq (he : i = j) (h : T.path x = T.path y) :
    (⟨i,x⟩ : Σ r, T.F r N) = ⟨j,y⟩ := by
  subst j
  exact congrArg (Sigma.mk i) (T.path_injective h)

end HalfTrees

/-- At each oriented atom the two stabilized factors identify its
intersection. An allowed local step is read backwards after flipping. -/
structure Halves (T : HalfTrees I E) (N : ℕ) (A : Type) where
  stable : ∀ n ≥ N, T.fixed n
  edge : I → E
  opposite : I → I
  rev : E → E
  involution : Involutive rev
  free : ∀ e, rev e ≠ e
  reverse : ∀ i, edge (opposite i) = rev (edge i)
  root : A → I
  flip : A → A
  twice : Involutive flip
  back : ∀ a, root (flip a) = opposite (root a)
  front : ∀ a, T.F (root a) N
  unique : Injective fun a =>
    ((⟨root a, front a⟩ : Σ i, T.F i N), (⟨root (flip a), front (flip a)⟩ : Σ i, T.F i N))
  step : A → A → Prop
  exists_step : ∀ a, ∃ b, step a b
  backward : ∀ a b, step a b → step (flip b) (flip a)
  distinct : ∀ a b, step a b → edge (root b) ≠ rev (edge (root a))
  transfer : ∀ a b, step a b →
    T.Correspondence (front a) (edge (root b)) (front b)

namespace Halves
variable {T : HalfTrees I E} (g : Halves T N A)

def center (a : A) := g.edge (g.root a)
def future (a : A) := T.path (g.front a)

def path (a : A) : ℤ → E
  | .ofNat 0 => g.center a
  | .ofNat (k+1) => g.future a k
  | .negSucc k => g.rev (g.future (g.flip a) k)

theorem center_flip (a : A) : g.center (g.flip a) = g.rev (g.center a) := by
  rw [center, g.back, g.reverse, center]

theorem turn (a : A) (n : ℤ) : g.path (g.flip a) n = g.rev (g.path a (-n)) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact g.center_flip a
    | succ k => exact (g.involution (g.future (g.flip a) k)).symm
  | negSucc k =>
    rw [Int.neg_negSucc]
    change g.rev (g.future (g.flip (g.flip a)) k) = g.rev (g.future a k)
    rw [g.twice]

theorem shift {a b : A} (h : g.step a b) (n : ℤ) :
    g.path b n = g.path a (n+1) := by
  have hf := g.transfer a b h
  have hr := g.transfer _ _ (g.backward a b h)
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact hf.head.symm
    | succ k => exact (hf.tail g.stable k).symm
  | negSucc k =>
    cases k with
    | zero =>
      change g.rev (g.future (g.flip b) 0) = g.center a
      rw [show g.future (g.flip b) 0 = g.center (g.flip a) from hr.head,
        g.center_flip, g.involution]
    | succ k =>
      rw [show Int.negSucc (k+1) + 1 = Int.negSucc k by omega]
      exact congrArg g.rev (hr.tail g.stable k)

theorem positive_reduced (a : A) (k : ℕ) :
    g.path a (k+1) ≠ g.rev (g.path a k) := by
  induction k generalizing a with
  | zero =>
    obtain ⟨b, hb⟩ := g.exists_step a
    rw [← g.shift hb]
    exact g.distinct a b hb
  | succ k ih =>
    obtain ⟨b, hb⟩ := g.exists_step a
    have h := ih b
    rw [g.shift hb, g.shift hb] at h
    exact h

theorem reduced (a : A) (n : ℤ) : g.path a (n+1) ≠ g.rev (g.path a n) := by
  cases n with
  | ofNat k => exact g.positive_reduced a k
  | negSucc k =>
    have h := g.positive_reduced (g.flip a) k
    rw [g.turn, g.turn, g.involution] at h
    rw [Int.negSucc_eq, show -(↑k + 1 : ℤ) + 1 = -↑k by omega]
    exact Ne.symm h

def names : Names A E where
  path := g.path
  next a := (g.exists_step a).choose
  flip := g.flip
  rev := g.rev
  involution := g.involution
  free := g.free
  step a := g.shift (g.exists_step a).choose_spec
  turn := g.turn
  reduced := g.reduced

theorem unique_sector {a b : A} (hr : g.root a = g.root b) (he : g.path a = g.path b) :
    a = b := by
  apply g.unique
  apply Prod.ext
  · exact HalfTrees.factor_eq hr (funext fun k => congrFun he (.ofNat (k+1)))
  · have hh : g.root (g.flip a) = g.root (g.flip b) := by rw [g.back, g.back, hr]
    exact HalfTrees.factor_eq hh (funext fun k => g.involution.injective
      (congrFun he (.negSucc k)))

variable [Fintype A]

theorem assignment (P : A → Prop)
    (sector : ∀ a b, P a → P b → g.center a = g.center b → g.root a = g.root b)
    (advance : ∀ a, P a → ∃ b, P b ∧ g.step a b)
    (c : Cycles g.names.perm) :
    (¬ ∃ a, P a ∧ cycle g.names.perm (g.names.name a) = c) ∨
    ∀ x : g.names.Name, cycle g.names.perm x = c → ∃! a, P a ∧ g.names.name a = x := by
  apply g.names.all_or_none
  · intro a b ha hb he
    exact g.unique_sector (sector a b ha hb (congrFun he 0)) he
  · intro a ha
    obtain ⟨b, hb, hs⟩ := advance a ha
    exact ⟨b, hb, g.shift hs⟩

end Halves
end
end Holant.Residual

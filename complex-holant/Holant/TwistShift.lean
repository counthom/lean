import Holant.ResidualCircuitNetwork
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A single cyclic permutation per circuit

A tuple fixed by first shifting positions at the selected edges and
then following the auxiliary pairing is constant in the sheet index.
-/

open Matrix
noncomputable section
namespace Holant.Measurement.Shift
open Classical Function Equiv Residual.Scaling.Words
variable {E K A : Type} [Fintype E] [DecidableEq E] [Fintype K] {σ : Perm E} {s : Finset E}

def rotate (K : Type) [Fintype K] : Perm K :=
  ((Fintype.equivFin K).trans (finRotate _)).trans (Fintype.equivFin K).symm

theorem fixed_fin {n : ℕ} (u : Fin n → A) (h : ∀ i, u (finRotate n i) = u i)
    (i j : Fin n) : u i = u j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have w (m : ℕ) (p : m < n+1) : u ⟨m,p⟩ = u 0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have t := h ⟨m,by omega⟩
        rw [finRotate_of_lt (show m < n by omega)] at t
        exact t.trans (ih _)
    exact (w _ i.isLt).trans (w _ j.isLt).symm

theorem fixed (u : K → A) (h : ∀ i, u (rotate K i) = u i) (i j : K) : u i = u j := by
  let e := Fintype.equivFin K
  have g : ∀ i, u (e.symm (finRotate _ i)) = u (e.symm i) := by
    intro k
    have q := h (e.symm k)
    change u (e.symm (finRotate _ (e (e.symm k)))) = _ at q
    rwa [Equiv.apply_symm_apply] at q
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using
    fixed_fin (u ∘ e.symm) g (e i) (e j)

def byEdge (K : Type) [Fintype K] (s : Finset E) (i : E) : Perm K :=
  if i ∈ s then rotate K else Equiv.refl K

omit [DecidableEq E] in
theorem later (d : Starts σ s) {a : E} (e : a ∈ s) (n : ℕ)
    (p : 0 < n) (l : n < minimalPeriod σ a) : (σ ^ n) a ∉ s := by
  intro u
  have q : (σ ^ n) a = a :=
    (d ((σ ^ n) a)).unique ⟨u,0,by simp⟩ ⟨e,n,rfl⟩
  have f := Starts.distinct_positions a (⟨n,l⟩ : Fin (minimalPeriod σ a))
    ⟨0,Starts.period_pos _ _⟩ (by simpa using q)
  exact p.ne (congrArg Fin.val f).symm

theorem constant (d : Starts σ s) (u : K → E → A)
    (h : ∀ j i, u (byEdge K s (σ i) j) (σ i) = u j i) (j k : K) (i : E) :
    u j i = u k i := by
  obtain ⟨⟨a,m⟩,rfl⟩ := d.bijective.surjective i
  let p := minimalPeriod σ a.val
  have l : 0 < p := Starts.period_pos _ _
  have g (t : K) (n : ℕ) (r : n < p) : u t ((σ ^ n) a.val) = u t a.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      have q := h t ((σ ^ n) a.val)
      rw [← Perm.mul_apply,← pow_succ',byEdge,ite_eq_right (later d a.2 _ (by omega) r)] at q
      exact q.trans (ih (by omega))
  have b (t : K) : u (rotate K t) a.val = u t a.val := by
    have q := h t ((σ ^ (p-1)) a.val)
    have w : (σ ^ p) a.val = a.val := by rw [Perm.coe_pow]; exact isPeriodicPt_minimalPeriod σ _
    rw [← Perm.mul_apply,← pow_succ',Nat.sub_add_cancel l,w,byEdge,ite_eq_left a.2] at q
    exact q.trans (g t _ (by omega))
  exact (g j m.val m.isLt).trans ((fixed (fun t => u t a.val) b j k).trans (g k m.val m.isLt).symm)

end Holant.Measurement.Shift

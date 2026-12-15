import Holant.PathPrefix

/-! # Exact multiplicative splitting for all path prefixes -/

open Matrix
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual

variable {P D J : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype D] [Fintype J] {H : Actions P} {B : D → Actions P}

omit [Nonempty P] in
theorem scalar_comm {X : Sq P} (h : scalars X) (Y : Sq P) : X * Y = Y * X := by
  obtain ⟨z,rfl⟩ := h
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

theorem Split.extend (e : J → D) (he : Function.Injective e)
    (h : Split H (fun j => B (e j))) (a : Simple H)
    (u : ∀ i, i ∉ Set.range e → B i = scalars) : Split H B := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      exact h.simple j
    rw [u i hi]
    exact simple_scalars
  · intro i X hx
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      exact h.sub j X hx
    rw [u i hi] at hx
    obtain ⟨z,rfl⟩ := hx
    exact a.scalar z
  · intro i j hne X Y hx hy
    by_cases hi : i ∈ Set.range e
    · obtain ⟨x,rfl⟩ := hi
      by_cases hj : j ∈ Set.range e
      · obtain ⟨y,rfl⟩ := hj
        exact h.commute x y (fun eq => hne (congrArg e eq)) X Y hx hy
      rw [u j hj] at hy
      exact (scalar_comm hy X).symm
    rw [u i hi] at hx
    exact scalar_comm hx Y
  · exact (Fintype.prod_of_injective e he (fun j => degree (B (e j))) (fun i => degree (B i))
      (fun i hi => by rw [u i hi,degree_scalars]) (fun _ => rfl)).symm.trans h.size

theorem scalar_split : Split (scalars (P := P)) (fun _ : D => scalars) := by
  refine ⟨fun _ => simple_scalars,fun _ _ h => h,fun _ _ _ _ _ h _ => scalar_comm h _,?_⟩
  simp [degree_scalars]

namespace System
variable {k : Subfield ℂ} {Γ : Menu} (g : System k Γ D) (i : D) (s : g.S i)

omit [Fintype D] in
theorem simple (w : List D) : Simple (g.alg i s w) := by
  induction w using List.reverseRecOn with
  | nil => rw [alg_nil]; exact simple_whole
  | append_singleton w e =>
    by_cases h : g.feasible i s (w ++ [e])
    · obtain ⟨j,t,L,r⟩ := h
      obtain ⟨m,b,H,K,r,f,_⟩ := r.cut
      obtain ⟨d⟩ := r.screen
      obtain ⟨u,rfl⟩ := f.one
      exact (d.refines s).simple u
    rw [infeasible h]
    exact simple_scalars

theorem branching (w : List D) :
    Split (g.alg i s w) (fun e => g.alg i s (w ++ [e])) := by
  by_cases h : g.feasible i s w
  · obtain ⟨j,t,L,r⟩ := h
    obtain ⟨d⟩ := r.screen
    exact Split.extend (g.toD j) (g.inj j) (d.refines s) (g.simple i s w) (d.outside s)
  have he (e : D) : g.alg i s (w ++ [e]) = scalars :=
    infeasible (fun e => h e.drop)
  simp_rw [infeasible h,he]
  exact scalar_split

end System
end Holant.Layout.Path

import Holant.GraphLong

/-! # A local transition takes an atom to one atom at the next edge -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}

theorem shorten (h : a.Stable n) (x : Root R) (w : Fin (n+1) → E × Bool)
    (hu : 2 ≤ degree (a.future x (List.ofFn w))) :
    a.future x (List.ofFn w) = a.future x (List.ofFn (Path.System.trim w)) := by
  let t : a.paths.Part x.1 x.2 (n+1) := ⟨w,hu⟩
  exact Path.System.fixed_part (g := a.paths) (h n le_rfl) x t

theorem shorten_joint (h : a.Stable n) (x : Root R)
    (u : Fin n → E × Bool) (v : Fin (n+1) → E × Bool)
    (hu : 2 ≤ degree (a.cross x (List.ofFn u) (List.ofFn v))) :
    a.cross x (List.ofFn u) (List.ofFn v) = a.joint x (u, Path.System.trim v) := by
  have he := (a.cross_simple _ _ _).large (a.past_simple _ _) (fun _ hx => hx.2) hu
  rw [a.past_degree] at he
  have hg := shorten h (back x) v he
  unfold joint cross past
  rw [hg]

def prepend (e : E × Bool) (v : Fin n → E × Bool) :=
  Fin.cons (α := fun _ => E × Bool) e v

omit [Fintype E] in
theorem prepend_eq (e : E × Bool) (v : Fin n → E × Bool) :
    List.ofFn (prepend e v) = e :: List.ofFn v := by
  simp [List.ofFn_succ,prepend]

variable {x z : Root R} {L : Link (Space x) (Space z)}

theorem expanded (h : a.Stable n) (d : a.Darts n) :
    part d = a.cross d.1 (List.ofFn (long d 1)) (List.ofFn d.2.val.2) := by
  unfold cross
  rw [long_eq h]
  rfl

theorem Pass.advance (h : a.Stable n) (p : a.Pass x z L) (d : a.Atom x n)
    (he : first (a := a) (n := n) ⟨x,d⟩ = z.1) :
    ∃ b : a.Atom z n, Isom L (a.joint x d.val) (a.joint z b.val) := by
  let r : a.Darts n := ⟨x,d⟩
  let u := fun i : Fin n => long r 1 i.succ
  let v := prepend (rev x.1) d.val.2
  have e : a.joint x d.val = a.cross x (z.1 :: List.ofFn u) (List.ofFn d.val.2) := by
    have e := expanded h r
    rw [List.ofFn_succ] at e
    rw [← he]
    exact e
  have f : Isom L (a.joint x d.val) (a.cross z (List.ofFn u) (List.ofFn v)) := by
    rw [e,show List.ofFn v = _ from prepend_eq _ _]
    exact p.shift _ _
  have g : 2 ≤ Path.degree (a.cross z (List.ofFn u) (List.ofFn v)) :=
    d.property.trans_eq (f.pull (a.cross_simple _ _ _) (a.closed_cross _ _ _)).2
  have eq := shorten_joint h z u v g
  rw [eq] at f g
  exact ⟨⟨_,g⟩,f⟩

end Holant.Layout.Network.Analysis

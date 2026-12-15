import Holant.GraphProducts
import Holant.PathNontrivial

/-! # The nontrivial two-sided factors and their two finite names -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} (a : Analysis k R N y)
    (x : Root R) (n : ℕ)

abbrev Atom := {p : Pair E n // 2 ≤ degree (a.joint x p)}
abbrev Darts := Σ z : Root R, a.Atom z n

theorem atoms : Path.Split whole (fun p : a.Atom x n => a.joint x p.val) := by
  have h := a.refine_both x n
  refine ⟨fun p => h.simple p.val,fun _ _ _ => trivial,fun p q e =>
    h.commute p.val q.val (fun t => e (Subtype.ext t)),?_⟩
  refine Eq.trans ?_ h.size
  refine Fintype.prod_of_injective Subtype.val Subtype.val_injective _ _ (fun p hp => ?_)
    (fun _ => rfl)
  have he : ¬2 ≤ degree (a.joint x p) := fun hn => hp ⟨⟨p,hn⟩,rfl⟩
  have hu := (h.simple p).positive
  omega

theorem atom_frame :
    Nonempty (Path.Coordinates (fun p : a.Atom x n => a.joint x p.val)) :=
  (a.atoms x n).coords

theorem atom_front (p : a.Atom x n) :
    2 ≤ degree (a.future x (List.ofFn p.val.1)) :=
  ((a.atoms x n).simple p).large (a.front_simple _ _) (fun _ hx => hx.1) p.property

variable {a x n}

def flipAt (p : a.Atom x n) : a.Atom (back x) n :=
  ⟨p.val.swap,by
    change 2 ≤ degree (a.cross (back x) (List.ofFn p.val.2) (List.ofFn p.val.1))
    rw [a.flip_degree]
    exact p.property⟩

theorem flip_at (p : a.Atom x n) : a.joint (back x) (flipAt p).val = dual (a.joint x p.val) :=
  a.cross_flip _ _ _

def flip (d : a.Darts n) : a.Darts n := ⟨back d.1,flipAt d.2⟩

theorem twice : Function.Involutive (flip (a := a) (n := n)) := by
  rintro ⟨⟨⟨e,b⟩,s⟩,p⟩
  cases b <;> rfl

def front (d : a.Darts n) : a.paths.tree.F d.1 n :=
  (⟨d.2.val.1,a.atom_front d.1 n d.2⟩ : a.paths.Part d.1.1 d.1.2 n)

theorem unique : Function.Injective (fun d : a.Darts n =>
    ((⟨d.1,front d⟩ : Σ r : Root R, a.paths.tree.F r n),
      (⟨(flip d).1,front (flip d)⟩ : Σ r : Root R, a.paths.tree.F r n))) := by
  rintro ⟨x,p⟩ ⟨z,q⟩ e
  have ez := congrArg (fun r => r.1.1) e
  change x = z at ez
  subst z
  have hp := congrArg (fun r => a.paths.tree.label r.1.1 n r.1.2) e
  have hq := congrArg (fun r => a.paths.tree.label r.2.1 n r.2.2) e
  exact congrArg (Sigma.mk x) (Subtype.ext (Prod.ext hp hq))

end Holant.Layout.Network.Analysis

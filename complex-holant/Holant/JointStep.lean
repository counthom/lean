import Holant.JointChild

/-! # One equal-copy graph and the entire family of recursive value graphs -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)

variable {U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X] {S : U → Edge} 
    {G : X → Ports (M ⊕ U)} {x : State (oldInput q t (physicalTypes S)) G}
    {u : State (newInput g t (physicalTypes S)) (Sheets.portList (J ⊕ J) G)}
    {c : Compression.Closed G} 
variable [Fintype I] [DecidableEq I] [DecidableEq X]
    {m : ℕ} {ls : List LineType} {ps : List Port} {f : FramesAt S}
open Measurement.Closing

set_option maxHeartbeats 1200000 in
structure Round (c : Compression.Closed G) (x : State (oldInput q t (physicalTypes S)) G)
    (f : FramesAt S) (ps : List Port) (ls : List LineType) (m : ℕ) where
  degree : Fusion.Degree G m
  ports : NextPorts g t f ps ls
  tests : PowerTable g t c x
  pairs : ∀ a, PairGraph g t a c x m
  children : ∀ a b, tests.test a b ≠ 0 → (pairs a).Child tests b f ps ls

theorem round [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (wide : ∀ i, 1 < (q (t i)).size)
    (h : Available k Γ x) (safe : SafeInput g t x)
    (w : NextPorts g t f ps ls) (d : Fusion.Degree G m) (c : Compression.Closed G) :
    Nonempty (Round g t c x f ps ls m) := by
  obtain ⟨r⟩ := power_table g t c hg hq wide h safe (fun i => (w.ready i).residual)
  let z := fun a => (pair_graph g t a c h d).some
  exact ⟨d,w,r,z,fun a b nz => ((z a).child b hg hq r w nz).some⟩

namespace Round
variable {g t} (r : Round g t c x f ps ls m)

abbrev Passed := {u : Choices g t × Sections S // r.tests.test u.1 u.2 ≠ 0}
abbrev child (i : r.Passed) := (r.children i.val.1 i.val.2 i.property).graph
abbrev divisor (i : r.Passed) := (r.pairs i.val.1).divisor

theorem value :
    closedValue x = ∑ i : r.Passed, (r.child i).scalar / r.divisor i := by
  rw [← r.tests.total]
  let F (u : Choices g t × Sections S) := pieceValue g t r.tests.old u.1 u.2 x
  have eq : ∑ i : r.Passed, F i.val = ∑ u, F u := by
    rw [Fintype.sum_subtype_add_sum_subtype (fun u => r.tests.test u.1 u.2 ≠ 0) F |>.symm]
    have z : ∀ i : {u : Choices g t × Sections S // ¬ r.tests.test u.1 u.2 ≠ 0}, F i.val = 0 :=
      fun i => not_ne_iff.mp (fun h => i.property ((r.tests.passes _ _).mpr h))
    rw [Finset.sum_eq_zero (s := Finset.univ) (fun i _ => z i),add_zero]
  rw [Fintype.sum_prod_type] at eq
  refine eq.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (r.children _ _ i.property).value

theorem input (i : r.Passed) : Diagram.Input k Γ ps ls (r.child i) :=
  (r.children _ _ i.property).input

theorem arity (i : r.Passed) (j : X) :
    (r.child i).arity j ≤ 2 * (Pairs.capacity (Sorts g) m * m) :=
  (r.children _ _ i.property).arity r.degree j

end Round
end Holant.Layout.Network.Faces

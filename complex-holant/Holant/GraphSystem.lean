import Holant.GraphStep

/-!
# A system indexed by directed edges

The bijection of incidences and signed edges reindexes all branch data.
The transport rule below is stated back on the actual local words.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual

variable {k : Subfield ℂ} {Γ : Menu} {D : Type}

structure Fan (k : Subfield ℂ) (Γ : Menu) (p : D → Point) (i : D) where
  J : Type
  [jf : Fintype J]
  [jd : DecidableEq J]
  dest : J → D
  inj : Function.Injective dest
  branch : Branch k Γ (p i) (fun u => p (dest u))
  coverage : branch.Covers

attribute [instance] Fan.jf Fan.jd

def system {p : D → Point} (f : ∀ i, Fan k Γ p i)
    (control : ∀ i, SlotControl k Γ (p i).w (p i).E)
    (wire : ∀ i, Has k Γ (p i).w 1) : System k Γ D where
  pt := p
  J i := (f i).J
  toD i := (f i).dest
  inj i := (f i).inj
  vertex i := (f i).branch
  coverage i := (f i).coverage
  control := control
  wire := wire

end Holant.Layout.Path

namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

structure Analysis (k' : Subfield ℂ) (R : E → Edge) (N : X → Node R) (y : Data R N) where
  k : Subfield ℂ
  Γ : Menu
  x : Data R N
  minimum : Minimum k k' Γ R N x y
  regular : Regular y
  closed : Closed R N

namespace Analysis
variable (a : Analysis k' R N y)

def fan (m : Incidence R N) :
    Path.Fan k' (atTarget R N y) (point R N y) (address R N m) where
  J := Neighbour m.2
  dest := away R N m.1 m.2
  inj := a.closed.next_distinct m.1 m.2
  branch := arm R N m.1 m.2 k' y
  coverage := a.minimum.coverage a.regular a.closed m.1 m.2

def fans (d : E × Bool) : Path.Fan k' (atTarget R N y) (point R N y) d :=
  (a.closed.equiv.apply_symm_apply d) ▸ a.fan (a.closed.equiv.symm d)

theorem read (m : Incidence R N) : a.fans (address R N m) = a.fan m := by
  have he (d : E × Bool) : HEq (a.fans d) (a.fan (a.closed.equiv.symm d)) := by
    unfold fans
    exact eqRec_heq _ _
  have t := he (a.closed.equiv m)
  erw [Equiv.symm_apply_apply] at t
  exact eq_of_heq t

def paths := Path.system a.fans (fun d => a.minimum.visible a.regular a.closed d.1 d.2) (a.closed.wire y)

theorem law (d : E × Bool) (f : Path.Fan k' (atTarget R N y) (point R N y) d)
    (h : f = a.fans d) (s : (point R N y d).S) (t : f.branch.Entry s) (l : f.J)
    (w : List (E × Bool)) (M : Sq ((point R N y d).V s)) :
    a.paths.alg d s (f.dest l :: w) M ↔
      ∃ U, t.link l M U ∧ a.paths.alg (f.dest l) (t.mark l) w U := by
  subst f
  exact Path.System.recurrence (g := a.paths) (i := d) (s := s) t l w M

theorem recurrence (i : X) (j : (N i).I) (t : Active y i) (l : Neighbour j)
    (w : List (E × Bool)) (M : Sq (letter R N i t.val j)) :
    a.paths.alg (toward R N i j) ((N i).sector t.val j) (away R N i j l :: w) M ↔
      ∃ U : Sq (letter R N i t.val l.val), Moves (row R N y i t.val) j l.val M Uᵀ ∧
        a.paths.alg (away R N i j l) ((N i).sector t.val l.val) w U := by
  have he := a.law _ _ (a.read ⟨i,j⟩).symm _ (a.minimum.enter a.regular i j t) l w M
  refine he.trans (exists_congr fun U => and_congr ?_ Iff.rfl)
  exact a.minimum.transfer a.regular i j t l M U

end Analysis
end Holant.Layout.Network

import Holant.GraphLeafSum

/-!
# Fixing all local instructions before seeing a graph

A policy chooses one instruction per entry of the closed list.
In particular, at every occurrence of a given split the same system
of physical converters is used. At every use of a measurement the
entire device is fixed.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]
open Measurement
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
open Layout.Strand

structure Division (k : Subfield ℂ) (Γ : Menu) (ps : List Port) (p : Port) where
  q : Port
  r : Port
  first : q ∈ ps
  second : r ∈ ps
  left : q.size < p.size
  right : r.size < p.size
  fork : Fork k Γ p q r
  system : System p
  legal : system.Legal k Γ
  parts : ∀ i, system.part i = q ∨ system.part i = r
  count : Fintype.card system.K = 2

namespace Division
variable (f : Division k Γ ps p)

def atPort (s : Port) : System s :=
  if h : s = p then h.symm ▸ f.system else (unchanged s).map.system

theorem same {s : Port} (h : s = p) :
    Fintype.card (f.atPort s).K = 2 ∧ ∀ j, (f.atPort s).part j = f.q ∨ (f.atPort s).part j = f.r := by
  subst s
  rw [atPort,dite_eq_left rfl]
  exact ⟨f.count,f.parts⟩

theorem other {s : Port} (h : s ≠ p) : f.atPort s = (unchanged s).map.system := by
  rw [atPort,dite_eq_right h]

theorem allowed {s : Port} (i : Has k Γ s.wire 1) : (f.atPort s).Legal k Γ := by
  by_cases h : s = p
  · subst s
    rw [atPort,dite_eq_left rfl]
    exact f.legal
  rw [f.other h]
  exact unchanged_legal i

def apply (D : Diagram X) : Diagram X := D.divide (fun e => f.atPort (D.W e))

theorem step {D : Diagram X} (h : Diagram.Input k Γ ps [] D) (t : Ready k Γ ps)
    (u : ∃ i, D.W i = p) :
    Diagram.ForkStep k Γ ps D (f.apply D) ∧ Diagram.Input k Γ ps [] (f.apply D) ∧
    Diagram.Growth 2 D (f.apply D) ∧ (f.apply D).scalar = D.scalar ∧
      (f.apply D).potential < D.potential := by
  obtain ⟨i,o⟩ := u
  exact h.divide_selected f.fork i o f.first f.second f.left f.right
    (fun e => f.atPort (D.W e)) (fun e => f.allowed (t _ (h.all e).1))
    (fun _ => f.same) (fun _ => f.other)

end Division

inductive Directive (k : Subfield ℂ) (Γ : Menu) (v : J → J ⊕ J → ℤ)
    (ps : List Port) (p : Port) : Type 1
  | residual (test : ResidualWire k Γ p.wire)
  | split (f : Division k Γ ps p)
  | measure (device : Device k Γ p.wire v) (large : 1 < p.size) (installed : device.Installed ps)

structure Policy (k : Subfield ℂ) (Γ : Menu) (v : J → J ⊕ J → ℤ) (ps : List Port) where
  ops : Operations k Γ v ps
  use : ∀ p ∈ ps, Directive k Γ v ps p

theorem Operations.policy (o : Operations k Γ v ps) : Nonempty (Policy k Γ v ps) := by
  have g (p : Port) (m : p ∈ ps) : Nonempty (Directive k Γ v ps p) := by
    cases o.actions p m with
    | residual t => exact ⟨.residual t⟩
    | measured l t i => exact ⟨.measure t l i⟩
    | @split q r b c l n y =>
      obtain ⟨a⟩ := y.fork
      obtain ⟨s,u,v,f⟩ := fork_exists a o.over
      exact ⟨.split ⟨q,r,b,c,l,n,a,s,u,v,f⟩⟩
  exact ⟨o,fun p m => (g p m).some⟩

end Holant.Tower

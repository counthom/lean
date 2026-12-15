import Holant.ProgramIdentity
import Holant.StrandFork

/-! # One simultaneous split in an unlabelled graph -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]

theorem Fork.factorization (a : Fork k Γ p q r) : Factorization k Γ p.wire q.wire r.wire :=
  ⟨a.I,a.fi,a.ni,a.i,a.P,a.Q,a.R,a.J,a.alpha,a.left,a.right,
    a.first,a.second,a.pack,a.unpack,a.retract,a.image⟩

namespace Diagram
open Strand
variable {D : Diagram X}

abbrev divide (D : Diagram X) (d : ∀ e, System (D.W e)) : Diagram X :=
  ⟨SplitEdges d,outTypes d,Strand.divide d D.G,Strand.closed d D.G D.closed,expand d D.G D.state⟩

def Fits (D : Diagram X) (ps : List Port) (ls : List LineType) (e : D.E) (T : System (D.W e)) :=
  ∀ i, (T.part i ∈ ps ∧ D.Full e) ∨ T.part i ∈ ls.map LineType.port

theorem Input.divide (h : Input k Γ ps ls D) (d : ∀ e, System (D.W e))
    (l : ∀ e, (d e).Legal k Γ) (f : ∀ e, D.Fits qs ls e (d e)) :
    Input k Γ qs ls (D.divide d) := by
  refine ⟨expand_available d D.G l h.available,?_⟩
  rintro ⟨e,j⟩
  rcases f e j with ⟨g,u⟩|g
  · refine Or.inl ⟨g,?_⟩
    rintro i ⟨t,a⟩ b
    exact expand_return d D.G D.state l i t (u i t (congrArg Sigma.fst b)) a
  exact Or.inr g

theorem Input.strands (h : Input k Γ (xs ++ p :: ys) ls D)
    (t : AvailableLines k Γ ls)
    (hg : Γ.over k) (fork : Fork k Γ p q r) (e : D.E) :
    ∃ T : System (D.W e), T.Legal k Γ ∧ Fintype.card T.K ≤ 2 ∧
      D.Fits (xs ++ q :: r :: ys) ls e T := by
  by_cases b : (D.W e = p ∧ D.Full e)
  · obtain ⟨T,g,u,c⟩ := fork_exists fork hg
    have v : ∃ T : System (D.W e), T.Legal k Γ ∧ Fintype.card T.K ≤ 2 ∧
        ∀ i, T.part i = q ∨ T.part i = r := by
      rw [b.1]
      exact ⟨T,g,c.le,u⟩
    obtain ⟨z,l,m,w⟩ := v
    refine ⟨z,l,m,fun i => Or.inl ⟨?_,b.2⟩⟩
    rcases w i with h|h <;> simp [h]
  refine ⟨(unchanged (D.W e)).map.system,unchanged_legal (h.wire t hg e),
    show Fintype.card Unit ≤ 2 by simp,fun _ => ?_⟩
  rcases h.types e with ⟨m,u⟩|m
  · have g : D.W e ≠ p := fun w => b ⟨w,u⟩
    refine Or.inl ⟨?_,u⟩
    change D.W e ∈ xs ++ q :: r :: ys
    simp only [List.mem_append,List.mem_cons,g,false_or] at m ⊢
    tauto
  exact Or.inr m

theorem divide_growth (d : ∀ e, System (D.W e)) (n : ∀ e, Fintype.card (d e).K ≤ 2) :
    Growth 2 D (D.divide d) := by
  constructor
  · change Fintype.card (Σ e, (d e).K) ≤ _
    rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun e _ => n e)).trans (by simp [mul_comm])
  intro i
  change Fintype.card (Σ j, (d ((D.G i).edge j)).K) ≤ _
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => n ((D.G i).edge j))).trans
    (by simp [arity,mul_comm])

theorem Input.split (h : Input k Γ (xs ++ p :: ys) ls D)
    (s : Stage k Γ Δ ls ms) (fork : Fork k Δ p q r) :
    ∃ (y : State D.W D.G) (d : ∀ e, System (D.W e)),
      Compression.Limit D.state y ∧ (∀ e, (d e).Legal k Δ) ∧
      Growth 2 D ((D.move y).divide d) ∧
      Input k Δ (xs ++ q :: r :: ys) ms ((D.move y).divide d) ∧
      ((D.move y).divide d).scalar = D.scalar := by
  obtain ⟨y,l,u,v⟩ := h.stage s
  choose d m n f using u.strands s.lines s.step.reach.over fork
  exact ⟨y,d,l,m,divide_growth (D := D.move y) d n,u.divide d m f,
    (expand_value d D.G m D.closed y).trans v⟩

end Diagram
end Holant.Tower

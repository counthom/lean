import Holant.ProgramSplit

/-! # The prescribed fork acts at every full occurrence of its type -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {r : Port}
open Compression Network Strand

namespace Fork
variable (f : Fork k Γ p q r)

def system : System p :=
  (realizeFork f (part_exists (p := q) f.first).choose
    (part_exists (p := r) f.second).choose
    (part_exists (p := q) f.first).choose_spec
    (part_exists (p := r) f.second).choose_spec).map.system

theorem legal (hg : Γ.over k) : f.system.Legal k Γ :=
  (realizeFork f (part_exists (p := q) f.first).choose
    (part_exists (p := r) f.second).choose
    (part_exists (p := q) f.first).choose_spec
    (part_exists (p := r) f.second).choose_spec).legal
    ⟨f.i,f.alpha,f.left.tensor f.right (f.alpha.copies hg)⟩ f.unpack f.pack

def applyAt (w : Port) (full : Prop) : System w :=
  if h : w = p ∧ full then h.1.symm ▸ f.system else (unchanged w).map.system

theorem applyAt_spec (w : Port) (full : Prop) (hg : Γ.over k)
    (wire : Has k Γ w.wire 1)
    (types : (w ∈ xs ++ p :: ys ∧ full) ∨ w ∈ ls.map LineType.port) :
    (f.applyAt w full).Legal k Γ ∧ Fintype.card (f.applyAt w full).K ≤ 2 ∧
    ∀ i, ((f.applyAt w full).part i ∈ xs ++ q :: r :: ys ∧ full) ∨
      (f.applyAt w full).part i ∈ ls.map LineType.port := by
  by_cases b : w = p ∧ full
  · obtain ⟨rfl,a⟩ := b
    rw [applyAt,dite_eq_left ⟨rfl,a⟩]
    refine ⟨f.legal hg,Fintype.card_bool.le,fun i => Or.inl ⟨?_,a⟩⟩
    change two q r i ∈ xs ++ q :: r :: ys
    cases i <;> simp [two]
  rw [applyAt,dite_eq_right b]
  refine ⟨unchanged_legal wire,show Fintype.card Unit ≤ 2 by simp,fun _ => ?_⟩
  rcases types with ⟨m,u⟩|m
  · have g : w ≠ p := fun d => b ⟨d,u⟩
    refine Or.inl ⟨?_,u⟩
    change w ∈ xs ++ q :: r :: ys
    simp only [List.mem_append,List.mem_cons,g,false_or] at m ⊢
    tauto
  exact Or.inr m

def strands (D : Diagram X) (e : D.E) := f.applyAt (D.W e) (D.Full e)

theorem divide (h : Diagram.Input k Γ (xs ++ p :: ys) ls D)
    (t : AvailableLines k Γ ls) (hg : Γ.over k) :
    (∀ e, (f.strands D e).Legal k Γ) ∧ Diagram.Growth 2 D (D.divide (f.strands D)) ∧
    Diagram.Input k Γ (xs ++ q :: r :: ys) ls (D.divide (f.strands D)) := by
  have a e := f.applyAt_spec _ _ hg (h.wire t hg e) (h.types e)
  exact ⟨fun e => (a e).1, Diagram.divide_growth _ (fun e => (a e).2.1),
    h.divide _ (fun e => (a e).1) (fun e => (a e).2.2)⟩

end Fork
end Holant.Tower

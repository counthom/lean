import Holant.RepeatCompression

/-!
# A uniform entry to the graph recursion

Even when a measurement was selected on the list, a graph not using
those types can go straight to the residual calculation.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]
variable {n m : ℕ}

namespace Stop

def needed : Stop k Γ ps ls m → Diagram X → Prop
  | .leaf _, _ => False
  | @Stop.measure _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ _ _ _, D =>
    ∃ e, D.W e ∈ a.measured ∧ D.W e ∉ ls.map LineType.port ∧ D.Full e

theorem unused [IsAlgClosed k] [ConjField k] (w : Stop k Γ ps ls m) (D : Diagram X)
    (h : Diagram.Input k Γ ps ls D) (u : ¬ w.needed D) : Diagram.Evaluated k Γ D := by
  cases w with
  | leaf t => exact h.terminal t
  | @measure rs qs d b N z v p l c a g t _ _ =>
    apply Diagram.Input.terminal _ t
    refine ⟨h.available,fun e => ?_⟩
    rw [List.map_append]
    by_cases old : D.W e ∈ ls.map LineType.port
    · exact Or.inr (List.mem_append_left _ old)
    obtain ⟨r,f⟩ := (h.types e).resolve_right old
    have r' := List.mem_append.mp (a.cover.mem_iff.mp r)
    exact Or.inl ⟨r'.resolve_left (fun x => u ⟨e,x,old,f⟩),f⟩

end Stop

theorem Prefix.enter [IsAlgClosed k] [ConjField k] (u : Prefix k Γ ps ls Δ qs ms n)
    (w : Stop k Δ qs ms m) (D : Diagram X) (h : Diagram.Input k Γ ps ls D) :
    ∃ T : Diagram X, u.Runs D T ∧ Diagram.Input k Δ qs ms T ∧
      Diagram.Growth (2^n) D T ∧ T.scalar = D.scalar ∧
      (¬ w.needed T → Diagram.Evaluated k Δ T) := by
  obtain ⟨T,g,b,t,e⟩ := u.execute D h
  exact ⟨T,g,b,t,e,w.unused T b⟩

theorem weight_bound (ps : List Port) (d : ℕ) (h : ∀ q ∈ ps, q.size ≤ d) :
    weight ps ≤ ps.length * Diagram.units d := by
  induction ps with
  | nil => simp [weight]
  | cons p ps ih =>
    rw [List.length_cons,add_mul,one_mul,add_comm,weight]
    exact Nat.add_le_add (Diagram.units_mono (h p List.mem_cons_self)) (ih fun q m => h q (List.mem_cons_of_mem _ m))

end Holant.Tower

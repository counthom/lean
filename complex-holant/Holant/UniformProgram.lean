import Holant.StageReserve
import Holant.ProgramTerminal

/-!
# A uniform program that can be run on every diagram

The next inventory includes the physical lines recording the new
outcomes and the prepared one-dimensional images of the old lines.
All choices of menus, types, converters, and measurement devices here
precede the input graph.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

inductive UniformProgram (k : Subfield ℂ) : Menu → List Port → List LineType → ℕ → Type 1
  | leaf {Γ Δ ps ls ms} (stage : Stage k Γ Δ ls ms) (endPoint : Terminal k Δ ps ms) :
      UniformProgram k Γ ps ls 0
  | split {Γ Δ xs ys ls ms d} {p q r : Port}
      (stage : Stage k Γ Δ ls ms) (left : q.size < p.size) (right : r.size < p.size)
      (fork : Fork k Δ p q r)
      (next : UniformProgram k Δ (xs ++ q :: r :: ys) ms d) :
      UniformProgram k Γ (xs ++ p :: ys) ls (d+1)
  | measure {Γ Δ ps rs qs ls ms ns d b N} [Nonempty (Index (2 * N))]
      {v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ}
      (stage : Stage k Γ Δ ls ms) (positive : 0 < N)
      (length : Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N)
      (code : IntegerRows (2 * N) v) (batch : Schedule k Δ v ps rs qs (b+1))
      (bound : weight qs + (b+1) ≤ weight ps)
      (inventory : batch.Inventory ms ns)
      (next : UniformProgram k Δ qs ns d) : UniformProgram k Γ ps ls (d+1)

namespace UniformProgram
variable {Γ : Menu} {k : Subfield ℂ} {ps : List Port} {ls : List LineType} {d : ℕ}

theorem depth (h : UniformProgram k Γ ps ls d) : d ≤ weight ps := by
  induction h with
  | leaf => exact Nat.zero_le _
  | split e l r f _ ih => exact Nat.succ_le_of_lt (ih.trans_lt (weight_decrease _ _ l r))
  | measure => omega

variable [IsAlgClosed k] [ConjField k]

theorem compile {Γ : Menu} (ps : List Port) (ls : List LineType)
    (hg : Γ.over k) (hq : NoQ k Γ) (id : Ready k Γ ps) (lines : AvailableLines k Γ ls) :
    ∃ d, Nonempty (UniformProgram k Γ ps ls d) := by
  obtain ⟨d,h⟩ := plan_list ps hg hq id
  cases h with
  | leaf e f =>
    obtain ⟨Δ,ms,u,⟨stage⟩⟩ := stage e hg hq lines
    exact ⟨0,⟨.leaf stage ((f.keep u).terminal u.over stage.free stage.lines).some⟩⟩
  | @split _ Ω xs ys d p q r e l t f _ =>
    obtain ⟨Δ,ms,u,⟨stage⟩⟩ := stage e hg hq lines
    have lt := weight_decrease xs ys l t
    obtain ⟨n,⟨w⟩⟩ := compile (xs ++ q :: r :: ys) ms u.over stage.free
      ((split_ready (q := q) (r := r) e id f).keep u) stage.lines
    exact ⟨n+1,⟨.split stage l t (f.keep u).fork.some w⟩⟩
  | @measure _ Ω ps rs qs d b N f v e pos len code h _ _ =>
    obtain ⟨Δ,ms,u,⟨stage⟩⟩ := stage e hg hq lines
    obtain ⟨Λ,l,z,ready,prepared⟩ := stage.lines.prepare u.over
    let a := stage.enlarge z
    have w := h.keep (u.trans z)
    let s := w.schedule.some
    have lt : weight qs < weight ps := by have := w.bound; omega
    obtain ⟨ns,t⟩ := s.inventory z.over ready prepared
    obtain ⟨n,⟨r⟩⟩ := compile qs ns z.over a.free w.ready t.available
    exact ⟨n+1,⟨.measure a pos len code s w.bound t r⟩⟩
termination_by weight ps
decreasing_by all_goals subst_vars; exact lt

end UniformProgram
end Holant.Tower

import Holant.PhaseLeaf

/-!
# The structural recursion with all converters and line types

Every vertex of the tree has one common orbit limit of its input
list. At each measurement there is a terminal support calculation
and a recursive value calculation. A call retains all the old lines
and adds only the new lines of its own branch.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}

/-- The support and single-copy children of a measurement use
the same residual projections and the same sector coordinates. -/
def SharedSectors {rs : List Port} {ls : List LineType}
    (support : Terminal k Γ rs ls) (qs : List Port) : Prop :=
  ∀ i, ∃ u, Prepared k Γ (rs.get i) (support.sect i) u ∧
    ∀ j, port (u j) ∈ qs

theorem Schedule.support {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ} {ps rs qs b} {ls : List LineType}
    (s : Schedule k Γ v ps rs qs b) (hg : Γ.over k) (hq : NoQ k Γ)
    (lines : AvailableLines k Γ ls) :
    ∃ t : Terminal k Γ rs (ls ++ s.leftLines), SharedSectors t qs := by
  choose z u p r using fun i : Fin rs.length => s.retained _ (List.get_mem rs i)
  exact ⟨⟨hg,hq,lines.append s.left_ready,z,fun i => (p i).residual⟩,
    fun i => ⟨u i,p i,r i⟩⟩

inductive Program (k : Subfield ℂ) : Menu → List Port → List LineType → ℕ → Type 1
  | leaf {Γ Δ ps ls ms} (stage : Stage k Γ Δ ls ms) (endPoint : Terminal k Δ ps ms) :
      Program k Γ ps ls 0
  | split {Γ Δ xs ys ls ms d} {p q r : Port}
      (stage : Stage k Γ Δ ls ms) (left : q.size < p.size) (right : r.size < p.size)
      (fork : Fork k Δ p q r)
      (next : Program k Δ (xs ++ q :: r :: ys) ms d) : Program k Γ (xs ++ p :: ys) ls (d+1)
  | measure {Γ Δ ps rs qs ls ms d b N} [Nonempty (Index (2 * N))]
      {v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ}
      (stage : Stage k Γ Δ ls ms) (positive : 0 < N)
      (length : Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N)
      (code : IntegerRows (2 * N) v) (batch : Schedule k Δ v ps rs qs (b+1))
      (bound : weight qs + (b+1) ≤ weight ps)
      (support : Terminal k Δ rs (ms ++ batch.leftLines)) (shared : SharedSectors support qs)
      (next : Program k Δ qs (ms ++ batch.rightLines) d) : Program k Γ ps ls (d+1)

theorem Program.depth {ps ls d} (h : Program k Γ ps ls d) : d ≤ weight ps := by
  induction h with
  | leaf => exact Nat.zero_le _
  | split e l r f _ ih => exact Nat.succ_le_of_lt (ih.trans_lt (weight_decrease _ _ l r))
  | measure => omega

variable {ps : List Port} {ls : List LineType}

theorem split_ready {p q r : Port} {xs ys} (e : Passage k Γ Δ)
    (id : Ready k Γ (xs ++ p :: ys)) (s : Factorization k Δ p.wire q.wire r.wire) :
    Ready k Δ (xs ++ q :: r :: ys) := by
  obtain ⟨iq,ir⟩ := s.identities e.reach.over
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact e.identity (id _ (List.mem_append.mpr (Or.inl h)))
  rcases List.mem_cons.mp h with rfl|h
  · exact iq
  rcases List.mem_cons.mp h with rfl|h
  · exact ir
  exact e.identity (id _ (by simp [h]))

variable [IsAlgClosed k] [ConjField k]

theorem compile {Γ : Menu} (ps : List Port) (ls : List LineType)
    (hg : Γ.over k) (hq : NoQ k Γ) (id : Ready k Γ ps) (lines : AvailableLines k Γ ls) :
    ∃ d, Nonempty (Program k Γ ps ls d) := by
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
    have p := h.keep u
    let s := p.schedule.some
    have lt : weight qs < weight ps := by have := p.bound; omega
    obtain ⟨n,⟨r⟩⟩ := compile qs (ms ++ s.rightLines) u.over stage.free p.ready
      (stage.lines.append s.right_ready)
    obtain ⟨l,hl⟩ := s.support u.over stage.free stage.lines
    exact ⟨n+1,⟨.measure stage pos len code s p.bound l hl r⟩⟩
termination_by weight ps
decreasing_by all_goals subst_vars; exact lt

end Holant.Tower

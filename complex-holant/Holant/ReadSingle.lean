import Holant.ReadSupport

/-! # One central summand from controls on a single exposed family -/

open Matrix
noncomputable section
namespace Holant.MarginalRead
open Classical Replica Residual

variable {A D Z S : Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {d : Bundle D} {z : Bundle Z}
  [Fintype A] [Fintype D]
  {I : Z → Type} [∀ t, Fintype (I t)]
  {P : ∀ t, I t → Sq A} {M : Z → Sq A} (w : MarginalRead k Γ a d)
  {V : S → Type} [∀ s, Fintype (V s)] {E : ∀ s, Matrix D (V s) ℂ}

def results (P : ∀ t, I t → Sq A) (M : Z → Sq A) (i : Σ t, I t) :=
  w.map (P i.1 i.2 * M i.1)

omit [∀ s, Fintype (V s)] in
theorem in_span (u : ∀ t, SupportProjection (M t) (∑ i, P t i)) (s : S) (t : Z) :
    restrictGate (E s) (w.map (M t)) ∈ Submodule.span ℂ
      (Set.range fun i => restrictGate (E s) (w.results P M i)) := by
  have he : (∑ i : I t, restrictGate (E s) (w.results P M ⟨t,i⟩)) =
      restrictGate (E s) (w.map (M t)) := by
    simp only [restrictGate,results,← Matrix.sum_mul,← Matrix.mul_sum,← map_sum,(u t).fixes]
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨⟨t,i⟩,rfl⟩

variable [DecidableEq A] [Fintype Z] [DecidableEq Z] [∀ t, DecidableEq (I t)]
  [∀ s, DecidableEq (V s)] [∀ s, Nonempty (V s)]

theorem unique (p : ∀ t, Pieces (P t)) (u : ∀ t, SupportProjection (M t) (∑ i, P t i))
    (e : CopyCone k Γ z)
    (h : SliceMap k Γ z (a ⊙ₕ a) (a ⊙ₕ a) (fun t => agreement (P t)))
    (g : SliceMap k Γ z a a M)
    (f : ∀ s, Frame (E s)) (q : ControlTest k Γ d E)
    (cover : ∀ s, ∃ t, IsUnit (restrictGate (E s) (w.map (M t))))
    {s : S} {t : Z} (r : w.Faithful (E s) (M t)) : Subsingleton (I t) := by
  cases isEmpty_or_nonempty (I t) with
  | inl h0 => exact inferInstance
  | inr h₀ =>
    have : Nonempty (Σ t, I t) := ⟨⟨t,Classical.choice h₀⟩⟩
    obtain ⟨L,hl,hf⟩ := w.coded_pieces e p h g
    have hr (s : S) : JointRanges (fun i => restrictGate (E s) (w.results P M i)) := by
      obtain ⟨v,hv⟩ := cover s
      exact jointRanges_of_unit_span (w.in_span u s v) hv
    have ht := q _ _ L (w.results P M) hl hf hr s
    apply (p t).one_of_directions (u t)
    intro i
    obtain ⟨c,hc⟩ := ht.compare_span (w.in_span u s t)
      (Set.mem_range_self ⟨t,i⟩) r.1
    exact ⟨c,r.compare (f s) (p t) (u t) hc⟩

end Holant.MarginalRead

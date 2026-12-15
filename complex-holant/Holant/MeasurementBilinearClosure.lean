import Holant.MeasurementBilinearRays

/-!
# A second basis without Hilbert-space coordinates

Only the nondegenerate bilinear trace form on the matrix-space algebra
is needed for separation. Test the bent letters against their bilinear
transposes. Each primitive central idempotent has rank one and yields
one ray of a projectively commuting spanning family.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {T W I J : Type} [Fintype T] [DecidableEq T] [Nonempty T]

structure TraceClosure (C : Subalgebra ℂ (Super T T)) : Prop where
  faithful : TraceFaithful C
  scalar_mem : scalarLine T ∈ C
  scalar_commute : ∀ X ∈ C, scalarLine T * X = X * scalarLine T
  scalar_action : ∀ X ∈ C, ∃ c : ℂ, act X 1 = c • 1
  bend_mem : ∀ X ∈ C, shuffle X ∈ C
  dual_mem : ∀ X ∈ C, traceDual X ∈ C

namespace TraceClosure
variable {C : Subalgebra ℂ (Super T T)} (h : TraceClosure C)
include h

omit [Nonempty T] in
theorem letter_mem {P : Super T T} (hp : P ∈ C) : traceLetter P ∈ C := by
  have he := C.smul_mem (h.bend_mem _ hp) (Fintype.card T : ℂ)
  exact C.mul_mem he (h.dual_mem _ he)

variable [Fintype W] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {c : Bundle J} {w : Bundle W}
  {E : TraceEmbedding (T × T) W} {M : I → Super T T} {N : J → Super T T}
  (d : MatrixSystem C)

theorem rank_one (hp : Presents M d.central)
    (hl : Displays k Γ a w E (fun i => shuffle (M i)))
    (hr : Displays k Γ a w E (fun i => traceDual (shuffle (M i))))
    (hn : Displays k Γ c w E N) (hs : Spans N C)
    (ha : Copies k Γ a) (hc : Copies k Γ c) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (x : d.X) : (d.central x).rank = 1 := by
  have hh : Displays k Γ a w E (fun i => traceLetter (M i)) := by
    simp only [traceLetter, traceDual_smul]
    exact (hl.scale (natCast_mem k _)).mul (hr.scale (natCast_mem k _)) ha
  have h1 : 1 ∈ Set.range (fun i => traceLetter (M i)) := by
    obtain ⟨j, hj⟩ := d.scalarLine_mem h.scalar_mem h.scalar_commute
    obtain ⟨i, hi⟩ := hp.full j
    exact ⟨i, by simp only [hi, hj, traceLetter_scalar]⟩
  have hm (i : I) : traceLetter (M i) ∈ C := by
    apply h.letter_mem
    rcases hp.valid i with hz | ⟨j, hj⟩
    · rw [hz]; exact C.zero_mem
    · rw [hj]; exact d.central_mem j
  have hw := hh.word_tests_in hn ha hc hq hk h1 hm hs h.faithful
  obtain ⟨i, hi⟩ := hp.full x
  have hu := h.bend_mem _ (d.central_mem x)
  exact hw.rank_one (by rw [d.central_mul, ite_eq_left rfl]) (d.central_ne x)
    (h.scalar_action _ hu) (h.scalar_action _ (h.dual_mem _ hu)) ⟨i, by simp only [hi]⟩

theorem basis (hp : Presents M d.central)
    (hl : Displays k Γ a w E (fun i => shuffle (M i)))
    (hr : Displays k Γ a w E (fun i => traceDual (shuffle (M i))))
    (hn : Displays k Γ c w E N) (hs : Spans N C)
    (ha : Copies k Γ a) (hc : Copies k Γ c) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (R : RaySystem G T),
      (∀ g h : G, g * h = h * g) ∧ Presents (scaledPairs M) (fun g => gateOf (R.U g)) := by
  have ht := h.rank_one d hp hl hr hn hs ha hc hq hk
  have hu (x) := h.bend_mem _ (d.central_mem x)
  obtain ⟨G, g, f, R, hg, he⟩ := central_lines_system
    (fun x => show d.central x * d.central x = d.central x by rw [d.central_mul, ite_eq_left rfl])
    ht d.total (fun x => h.scalar_action _ (hu x))
    (fun x y => (d.central_commute y (hu x)).symm)
  refine ⟨G, g, f, R, hg, ?_, ?_⟩
  · intro i
    rcases hp.valid i with hz | ⟨x, hx⟩
    · left
      rw [scaledPairs, hz, show realigned (0 : Super T T) = 0 from rfl, smul_zero]
    · have hmem : scaledPairs d.central x ∈ Set.range (fun g => gateOf (R.U g)) := by
        rw [← he]; exact ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hmem
      exact Or.inr ⟨y, by rw [scaledPairs, hx]; exact hy.symm⟩
  · intro y
    have hmem : gateOf (R.U y) ∈ Set.range (scaledPairs d.central) := by
      rw [he]; exact ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hmem
    obtain ⟨i, hi⟩ := hp.full x
    exact ⟨i, by rw [scaledPairs, hi]; exact hx⟩

end TraceClosure
end
end Holant.Measurement

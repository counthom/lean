import Holant.MeasurementSectorSum

/-!
# Physical exposure of the simultaneous oriented family

Each row uses the same three classical reciprocal factors. All sums use
the same physical disjoint-union alphabet. In particular no linear sum
of independently pinned sector gadgets is used.
-/

namespace Holant.Measurement.Corners
open Matrix
noncomputable section

variable {W B J A L : Type} {D G : B → Type}
  [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype A] [DecidableEq A] [Fintype B] [∀ b, DecidableEq (D b)] [∀ b, Fintype (D b)]
  [∀ b, CommGroup (G b)] [∀ b, Fintype (G b)] [DecidableEq (Σ b, G b)]
  (S : Corners W D) (P : ∀ b, RaySystem (G b) (D b))
  {k : Subfield ℂ} {Γ : Menu} {t : Bundle (Σ b, G b)} {w : Bundle W}
  {a : Bundle A} {e : A ≃ (J → W)} {v : J → J ⊕ J → ℤ} {q : ℕ}

theorem summand_exposed (h : Exposed k Γ t (w ⊙ₕ w) (S.paired P)) (hc : Copies k Γ t)
    (hi : Has k Γ w 1) (hd : Draw k Γ t (reciprocal D)) (hs : Sites w a e)
    (hv : IntegerRows q v) (i : J) :
    Exposed k Γ (t ⊙ₕ t) (a ⊙ₕ a) (fun z => S.summand P e v i z.1 z.2) := by
  have hh := (S.embedded_row P h hc hi hs hv i).lift_right hc
  have ht := hc.product hc
  have hl : Draw k Γ (t ⊙ₕ t) (fun z => reciprocal D z.1) := by
    apply Draw.without_change (.pair hd (hc.ones true))
    exact fun _ => mul_one _
  have hu := hh.weight ht (h.product h).crossed
  apply Draw.without_change (((hu.weight ht hl).weight ht hl).weight ht hl)
  rintro ⟨⟨x, y⟩, r, s⟩
  simp only [summand, amplitude, pow_succ, pow_zero, one_mul, smul_smul, mul_assoc]

theorem words_exposed [Fintype L] [DecidableEq L] {c : Bundle L}
    {f : L ≃ (J → Σ b, G b)}
    (h : Exposed k Γ t (w ⊙ₕ w) (S.paired P)) (hc : Copies k Γ t)
    (hi : Has k Γ w 1) (hd : Draw k Γ t (reciprocal D)) (hs : Sites w a e)
    (hl : Sites t c f) (hv : IntegerRows q v) :
    Exposed k Γ c (a ⊙ₕ a) (fun s => S.wordSum P e v (f s)) := by
  let T (i : J) (z : L × L) := S.summand P e v i (f z.1 i) (f z.2 i)
  have he (i : J) : Exposed k Γ (c ⊙ₕ c) (a ⊙ₕ a) (T i) :=
    hl.extract hc i (S.summand_exposed P h hc hi hd hs hv i)
  have hu := hl.repeated.copies hc
  have hh := Exposed.ordered T (hu.product hu) ((hs.repeated.pair hs.repeated).identity hi)
    he Finset.univ.toList
  have heq (s : L) : (∑ l : L, S.term P e v (f s) (f l)) = S.wordSum P e v (f s) :=
    f.sum_comp (S.term P e v (f s))
  rw [← funext heq]
  exact hh.sum_labels hu

variable [∀ b, Nonempty (D b)]

theorem aligned_name [Nonempty (Σ b, J → G b)] {N : ℕ}
    (h : Exposed k Γ t (w ⊙ₕ w) (S.paired P)) (hc : Copies k Γ t)
    (hi : Has k Γ w 1) (hd : Draw k Γ t (reciprocal D)) (hs : Sites w a e)
    (hn : ∀ b, Fintype.card (G b) ∣ N) (hv : IntegerRows (2 * N) v) :
    ∃ Δ, Extends k Γ Δ ∧ NamedLines k Δ (a ⊙ₕ a) (S.aligned P e v) := by
  classical
  obtain ⟨L, c, f, hl⟩ := Sites.exists_sites t J
  let : Finite L := c.finite
  let : Fintype L := Fintype.ofFinite L
  have hh := S.words_exposed P h hc hi hd hs hl hv
  have hu := S.word_presents P e v
  apply (S.aligned_resolution P e hn hv).name hh (hl.repeated.copies hc)
  constructor
  · exact fun l => hu.valid (f l)
  · intro x
    obtain ⟨s, he⟩ := hu.full x
    obtain ⟨l, rfl⟩ := f.surjective s
    exact ⟨l, he⟩

end
end Holant.Measurement.Corners

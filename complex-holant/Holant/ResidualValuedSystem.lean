import Holant.ResidualIntegralTransport

/-!
# Integral frames on the actual travelling factors

The dimensions may vary across components. Work separately at each
positive cardinality, extending by identity on all other components.
The chosen bases and the integral inverse matrices are then returned
in the original index types.
-/

namespace Holant.Residual
open Matrix Classical Polynomial
noncomputable section

variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {O : ValuationSubring ℂ}

theorem UniformValue.relabel {M : Sq A} (h : UniformValue O M) (e : D ≃ A) :
    UniformValue O (M.submatrix e e) := by
  have he : (M.submatrix e e).charpoly = M.charpoly := charpoly_reindex e.symm M
  intro x hx y hy
  rw [mem_spectrum_iff_isRoot_charpoly, he, ← mem_spectrum_iff_isRoot_charpoly] at hx hy
  exact h _ hx _ hy

theorem UniformValue.identity : UniformValue O (1 : Sq D) := by
  have he (x : ℂ) (hx : x ∈ spectrum ℂ (1 : Sq D)) : x = 1 := by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_one, Polynomial.IsRoot.def,
      eval_pow, eval_sub, eval_X, eval_one] at hx
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hx)
  intro x hx y hy
  rw [he x hx, he y hy]

def IntegralPair (O : ValuationSubring ℂ) (M : Matrix A B ℂ) :=
  ∃ N : Matrix B A ℂ, M * N = 1 ∧ N * M = 1 ∧ ∀ i j, M i j ∈ O ∧ N j i ∈ O

theorem Unimodular.relabel {M : Sq D} (h : Unimodular O M) (e : A ≃ D) (f : B ≃ D) :
    IntegralPair O (M.submatrix e f) := by
  refine ⟨M⁻¹.submatrix f e, ?_, ?_, fun _ _ => ⟨h.entry _ _, h.inv.entry _ _⟩⟩
  · rw [submatrix_mul_equiv, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.unit),
      submatrix_one_equiv]
  · rw [submatrix_mul_equiv, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h.unit),
      submatrix_one_equiv]

theorem Unimodular.pull {M : Matrix A B ℂ} {U V : Sq D} {c : ℂ}
    (e : D ≃ A) (f : D ≃ B)
    (h : Unimodular O (U⁻¹ * (c • M.submatrix e f) * V)) :
    IntegralPair O ((U.submatrix e.symm e.symm)⁻¹ * (c • M) * V.submatrix f.symm f.symm) := by
  have hh : c • M =
      (c • M.submatrix e f).submatrix e.symm f.symm := by ext; simp
  rw [inv_submatrix_equiv, hh, submatrix_mul_equiv, submatrix_mul_equiv]
  exact h.relabel _ _

namespace Chain.System
variable {S E X : Type} (d : System S E X)

def dim (s : S) := Fintype.card (d.D s)

theorem positive (s : S) : 0 < d.dim s := Fintype.card_pos

def index {s : S} {r : ℕ} (h : d.dim s = r) : Fin r ≃ d.D s :=
  Fintype.equivOfCardEq ((Fintype.card_fin _).trans h.symm)

def model (r : ℕ) (e : E) : Sq (Fin r) :=
  if h : d.dim (d.dst e) = r ∧ d.dim (d.src e) = r then
    (d.word e).matrix.submatrix (d.index h.1) (d.index h.2) else 1

def Special (O : ValuationSubring ℂ) :=
  ∀ s, ∃ (es : List E) (p : d.Open s s), d.Evaluates es p ∧ es ≠ [] ∧ UniformValue O p.matrix

variable {d} {s t : S} {es : List E} {p : d.Open s t} (hd : d.Local)

include hd

theorem same_dim (e : E) : d.dim (d.dst e) = d.dim (d.src e) := (hd e).regular.card

theorem model_unit (r : ℕ) (e : E) : IsUnit (d.model r e) := by
  unfold model
  split
  · next h =>
    obtain ⟨R, _, he⟩ := (hd e).regular
    apply (isUnit_iff_isUnit_det _).mpr
    apply isUnit_det_of_left_inverse (B := R.submatrix (d.index h.2) (d.index h.1))
    rw [submatrix_mul_equiv, he, submatrix_one_equiv]
  · exact isUnit_one

theorem Evaluates.on_model (h : d.Evaluates es p) {r : ℕ}
    (ht : d.dim t = r) (hs : d.dim s = r) :
    motion (d.model r) es = p.matrix.submatrix (d.index ht) (d.index hs) := by
  induction h with
  | nil => exact (submatrix_one_equiv _).symm
  | cons e _ ih =>
    have hu := (same_dim hd e).trans hs
    rw [motion, ih ht hu, model, dite_eq_left ⟨hu, hs⟩, submatrix_mul_equiv]
    rfl

theorem Evaluates.off_model (h : d.Evaluates es p) {r : ℕ} (hs : d.dim s ≠ r) :
    motion (d.model r) es = 1 := by
  induction h with
  | nil => rfl
  | cons e _ ih =>
    rw [motion, ih (fun he => hs ((same_dim hd e).symm.trans he)), model,
      dite_eq_right (fun h => hs h.2), Matrix.one_mul]

theorem coherent_model (ht : d.Tested) (r : ℕ) : Coherent d.src d.dst (d.model r) := by
  intro s t es fs he hf hl
  obtain ⟨p, hp⟩ := evaluation he
  obtain ⟨q, hq⟩ := evaluation hf
  by_cases hs : d.dim s = r
  · have hu := (hp.carries hd).regular.card.trans hs
    obtain ⟨c, _, hc⟩ := hp.compare hq hd ht hl
    exact ⟨c, by rw [hp.on_model hd hu hs, hq.on_model hd hu hs, hc]; rfl⟩
  · exact ⟨1, by rw [hp.off_model hd hs, hq.off_model hd hs, one_smul]⟩

theorem special_model (hs : d.Special O) (r : ℕ) : SpecialReturn O d.src d.dst (d.model r) := by
  intro s
  obtain ⟨es, p, hp, hn, hu⟩ := hs s
  refine ⟨es, hp.walk, hn, ?_⟩
  by_cases he : d.dim s = r
  · rw [hp.on_model hd he he]
    exact hu.relabel _
  · rw [hp.off_model hd he]
    exact .identity

theorem at_size (ht : d.Tested) (hr : Recurrent d.src d.dst) (hs : d.Special O)
    (r : ℕ) (hn : 0 < r) :
    ∃ (B : S → Sq (Fin r)) (c : E → ℂ), (∀ s, IsUnit (B s)) ∧ (∀ e, c e ≠ 0) ∧
      ∀ e, Unimodular O ((B (d.dst e))⁻¹ * (c e • d.model r e) * B (d.src e)) := by
  have hne : Nonempty (Fin r) := ⟨⟨0, hn⟩⟩
  exact Coherent.integral_transport (coherent_model hd ht r) hr
    (model_unit hd r) (special_model hd hs r)

/-- Integral matrices in both directions after a single basis choice at
each state. The remaining nonzero scalar belongs to that word. -/
theorem integral_frames (ht : d.Tested) (hr : Recurrent d.src d.dst) (hs : d.Special O) :
    ∃ (B : ∀ s, Sq (d.D s)) (c : E → ℂ), (∀ s, IsUnit (B s)) ∧ (∀ e, c e ≠ 0) ∧
      ∀ e, IntegralPair O ((B (d.dst e))⁻¹ * (c e • (d.word e).matrix) * B (d.src e)) := by
  choose B c hb hc hv using at_size hd ht hr hs
  let U (s : S) := (B _ (d.positive s) s).submatrix (d.index (s := s) rfl).symm
    (d.index (s := s) rfl).symm
  let a (e : E) := c _ (d.positive (d.src e)) e
  have he (s : S) (r : ℕ) (h : d.dim s = r) :
      U s = (B r (h ▸ d.positive s) s).submatrix (d.index h).symm (d.index h).symm := by
    subst r; rfl
  refine ⟨U, a, fun s => (isUnit_submatrix_equiv _ _).mpr (hb _ _ _),
    fun e => hc _ _ e, fun e => ?_⟩
  have ht' := same_dim hd e
  have h := hv _ (d.positive (d.src e)) e
  rw [model, dite_eq_left ⟨ht', rfl⟩] at h
  rw [he _ _ ht']
  exact Unimodular.pull _ _ h


omit hd in
def incoming (d : System S E X) (e : E) :=
  partialLeft ((d.word e).tensor * (d.word e).tensorᴴ)

omit hd in
def outgoing (d : System S E X) (e : E) :=
  partialLeft (flip (d.word e).tensor * (flip (d.word e).tensor)ᴴ)

variable [Fintype S] [Fintype E] [DecidableEq S]

/-- Transpose balance on the actual incident sector marginals. -/
def Balanced (d : System S E X) : Prop :=
  ∀ s, (∑ e, if h : d.src e = s then
    cast (congrArg (fun t => Sq (d.V t)) h) (d.outgoing e) else 0) =
      (∑ e, if h : d.dst e = s then
        cast (congrArg (fun t => Sq (d.V t)) h) (d.incoming e) else 0)ᵀ

theorem recurrent (hb : d.Balanced) : Recurrent d.src d.dst := by
  apply recurrent_of_cycles
  apply closed_of_sector_balance d.src d.dst
    (fun e => rows (flip (d.word e).tensor)) (fun e => rows (d.word e).tensor)
  · intro e he
    have hu := (hd e).input
    rw [Full, rows_gram, he, Matrix.zero_mul] at hu
    exact hu.ne_zero rfl
  · intro e
    exact ⟨⟨fun p => (p.2.1, p.1, p.2.2), fun q => (q.2.1, q.1, q.2.2),
      fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
  · intro s
    simpa only [outgoing, incoming, rows_gram] using hb s

/-- All conclusions of the state-graph transport argument, with the
tested terminal contractions and distinguished returns as inputs. -/
theorem integral_of_balance (ht : d.Tested) (hb : d.Balanced) (hs : d.Special O) :
    ∃ (B : ∀ s, Sq (d.D s)) (c : E → ℂ), (∀ s, IsUnit (B s)) ∧ (∀ e, c e ≠ 0) ∧
      ∀ e, IntegralPair O ((B (d.dst e))⁻¹ * (c e • (d.word e).matrix) * B (d.src e)) :=
  integral_frames hd ht (recurrent hd hb) hs

end Chain.System
end
end Holant.Residual

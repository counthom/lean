import Holant.MeasurementSectorExpose

/-!
# Reading a sector from a line label

Both line measurements can be expanded into the ambient space using the
two named image conversions. The trace against the corresponding sector
identity is exactly the zero-one indicator of the line's sector.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {W B I A J : Type} {D G : B → Type}
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {w : Bundle W} {t : Bundle I}

theorem Exposed.dual_gate {M : I → Sq W} (h : Exposed k Γ t w M) :
    Exposed k Γ t w.dual (fun i => (M i)ᵀ) := by
  unfold Exposed ends
  rw [Bundle.dual_dual]
  exact Draw.perm (.prod (.refl _) (.comm _ _)) h

variable [DecidableEq B]

def sectorIndicator (z : B × (Σ b, G b)) : ℂ := if z.1 = z.2.1 then 1 else 0

def Reads [Finite (Σ b, G b)] [Nonempty (Σ b, G b)] [DecidableEq (Σ b, G b)]
    (k : Subfield ℂ) (Γ : Menu) (c : Bundle B) (w : Bundle W)
    (Q : (Σ b, G b) → Sq W) : Prop :=
  ∃ (m : ℕ), Copies k Γ (label (Σ b, G b) m) ∧
    Exposed k Γ (label (Σ b, G b) m) w Q ∧
    Draw k Γ (c ⊙ₕ label (Σ b, G b) m) (sectorIndicator (G := G))

namespace Corners
variable [Fintype W] [∀ b, DecidableEq (D b)] [∀ b, Fintype (D b)]
  (S : Corners W D) {c : Bundle B}

theorem indicator {u : Bundle (Σ b, G b)} {P : ∀ b, G b → Sq (D b)}
    (ht : ∀ b g, (P b g).trace = 1)
    (hp : Exposed k Γ c w (fun b => S.into b 1))
    (hf : Exposed k Γ u w (fun x => S.into x.1 (P x.1 x.2))) :
    Draw k Γ (c ⊙ₕ u) sectorIndicator := by
  apply Draw.without_change (hp.product hf).trace
  rintro ⟨b, q, i⟩
  change (S.into b 1 * S.into q (P q i)).trace = if b = q then 1 else 0
  by_cases he : b = q
  · subst q
    rw [S.into_mul, Matrix.one_mul, S.into_trace, ht, ite_eq_left rfl]
  · rw [S.into_other he, trace_zero, ite_eq_right he]

omit [DecidableEq B] in
theorem matrixSpace_sector (b : B) :
    S.matrixSpace.into b 1 = S.into b 1 ⊗ₖ (S.into b 1)ᵀ := by
  simp only [into, matrixSpace, Matrix.mul_one, transpose_mul, mul_kronecker_mul]

variable [Fintype B] [Nonempty B] [∀ b, Nonempty (D b)]
  [∀ b, CommGroup (G b)] [∀ b, Fintype (G b)] (P : ∀ b, RaySystem (G b) (D b))
  {n : ℕ}

theorem mixed_read [DecidableEq W] [Nonempty (Σ b, G b)] [DecidableEq (Σ b, G b)]
    (hl : Labels k Γ n w (fun b => S.into b 1))
    (hn : NamedLines k Γ (ends w) (S.mixed P)) :
    Reads k Γ (label B n) (ends w) (S.mixed P) := by
  have hp : Exposed k Γ (label B n) w (fun b => S.into b 1) := hl.controlDraw true
  have hu : Exposed k Γ (label B n) (ends w) (fun b => S.matrixSpace.into b 1) := by
    simp_rw [S.matrixSpace_sector]
    exact hp.tensor hp.dual_gate (Copies.atom hl)
  obtain ⟨m, hc, he⟩ := (S.mixed_partial P).expose hn
  refine ⟨m, hc, he, ?_⟩
  rw [funext (S.mixed_eq P)] at he
  exact S.matrixSpace.indicator (G := G) (P := fun b => (P b).mixedGate)
    (fun b => (P b).mixedGate_trace) hu he

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Nonempty J] [Fintype A] [DecidableEq A]
  {e : A ≃ (J → W)} {v : J → J ⊕ J → ℤ}

omit [∀ b, Nonempty (D b)] in
theorem replicas_exposed (hs : Sites w a e)
    (hi : Has k Γ w 1) (hl : Labels k Γ n w (fun b => S.into b 1)) :
    Exposed k Γ (label B n) (a ⊙ₕ a) (fun b => (S.replicas (doubles e)).into b 1) := by
  have hc := Copies.atom hl
  have hp : Exposed k Γ (label B n) w (fun b => S.into b 1) := hl.controlDraw true
  let T (i : J) (b : B) := axis e i i (S.into b 1) (S.into b 1)
  have he (i : J) : Exposed k Γ (label B n) (a ⊙ₕ a) (T i) :=
    hs.expose_axis (hp.tensor hp hc) hc hi i i
  have hh := Exposed.ordered T hc ((hs.repeated.pair hs.repeated).identity hi) he Finset.univ.toList
  have ht (b : B) : (Finset.univ.toList.map fun i => T i b).prod =
      (S.replicas (doubles e)).into b 1 := by
    rw [S.replicas_one]
    exact ordered_axes _ _
  rw [funext ht] at hh
  exact hh

theorem aligned_read [Nonempty (Σ b, J → G b)] [DecidableEq (Σ b, J → G b)]
    {N : ℕ} (hs : Sites w a e) (hi : Has k Γ w 1)
    (hl : Labels k Γ n w (fun b => S.into b 1)) (hn : ∀ b, Fintype.card (G b) ∣ N)
    (hv : IntegerRows (2 * N) v) (hp : NamedLines k Γ (a ⊙ₕ a) (S.aligned P e v)) :
    Reads k Γ (label B n) (a ⊙ₕ a) (S.aligned P e v) := by
  have hu := S.replicas_exposed hs hi hl
  obtain ⟨m, hc, he⟩ := (S.aligned_resolution P e hn hv).expose hp
  refine ⟨m, hc, he, ?_⟩
  exact (S.replicas (doubles e)).indicator (G := fun b => J → G b)
    (P := fun b => (P b).measurement v)
    (fun b => ((P b).measurement_resolution (hn b) hv).trace_one) hu he

end Corners
end
end Holant.Measurement

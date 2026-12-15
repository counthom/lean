import Holant.MeasurementRectangle

/-!
# Exposed word families

These are diagrams in the shared signed-wire calculus. Independent products
use the original tuple of slots. Pointwise products identify the two copies
of the label by an equality tensor. The classical outputs admit arbitrary
multiplicative reweightings that preserve the coefficient field.
-/

namespace Holant.Measurement
open Matrix
open scoped Pointwise
noncomputable section

variable {I J D : Type} {k : Subfield ℂ} {Γ Δ : Menu}
variable {a : Bundle I} {c : Bundle J} {b : Bundle D}

def Exposed (k : Subfield ℂ) (Γ : Menu) (a : Bundle I) (b : Bundle D)
    (M : I → Sq D) : Prop :=
  Draw k Γ (a ⊙ₕ ends b) (fun z => M z.1 z.2.1 z.2.2)

theorem Copies.empty (hg : Γ.over k) : Copies k Γ Bundle.empty where
  over := hg
  pin s i := by
    have hh : signedBundle Bundle.empty s = Bundle.empty := by cases s <;> rfl
    rw [hh]
    apply Draw.without_change (.scalar 1 k.one_mem)
    intro u
    simp [pinFn]
  copy r s t := by
    have hh (u) : signedBundle Bundle.empty u = Bundle.empty := by cases u <;> rfl
    rw [hh, hh, hh]
    have he := Draw.scalar (Γ := Γ) 1 k.one_mem
    apply Draw.without_change (.pair he (.pair he he))
    intro z
    simp [copyFn]

namespace Exposed
variable {M : I → Sq D} {N : J → Sq D}

theorem keep (h : Exposed k Γ a b M) (e : Extends k Γ Δ) : Exposed k Δ a b M :=
  Draw.mono e.keep h

theorem constant {X : Sq D} (h : Has k Γ b X) :
    Exposed k Γ Bundle.empty b (fun _ => X) := by
  apply Draw.without_change (.pair (Draw.scalar 1 k.one_mem) h)
  intro z
  exact one_mul _

theorem pin [Fintype I] [DecidableEq I] (h : Exposed k Γ a b M)
    (hc : Copies k Γ a) (i : I) : Has k Γ b (M i) := by
  apply Draw.without_change (Draw.applyLeft (a := a) (hc.pin false i) h)
  intro z
  simp [pinFn]

theorem sum [Fintype I] [DecidableEq I] (h : Exposed k Γ a b M)
    (hc : Copies k Γ a) : Has k Γ b (∑ i, M i) := by
  apply Draw.without_change (Draw.applyLeft (a := a) (hc.ones false) h)
  intro z
  simp [Matrix.sum_apply]

theorem tied [Fintype I] [DecidableEq I] {F : I × I → Sq D}
    (h : Exposed k Γ (a ⊙ₕ a) b F) (hc : Copies k Γ a) :
    Exposed k Γ a b (fun i => F (i, i)) := by
  apply Draw.without_change (Draw.join (i := a ⊙ₕ a) (hc.copy true false false) h)
  rintro ⟨i, u, v⟩
  rw [Finset.sum_eq_single (i, i)]
  · simp [copyFn]
  · rintro ⟨j, l⟩ _ hn
    have hh : ¬ (i = j ∧ i = l) := by
      rintro ⟨rfl, rfl⟩
      exact hn rfl
    simp [copyFn, hh]
  · simp

variable [Fintype D]

theorem product (h : Exposed k Γ a b M) (g : Exposed k Γ c b N) :
    Exposed k Γ (a ⊙ₕ c) b (fun z => M z.1 * N z.2) := by
  have p := Draw.perm (.symm (.assoc a b b.dual)) h
  have q := Draw.perm (((Bundle.Perm.assoc c b b.dual).symm.trans
    (.prod (.comm c b) (.refl b.dual))).trans (.assoc b c b.dual)) g
  exact Draw.interchange (Draw.join (i := b) p q)

theorem mul [Fintype I] [DecidableEq I] {L : I → Sq D}
    (h : Exposed k Γ a b M) (g : Exposed k Γ a b L) (hc : Copies k Γ a) :
    Exposed k Γ a b (fun i => M i * L i) := (h.product g).tied hc

theorem trace (h : Exposed k Γ a b M) :
    Draw k Γ a (fun i => (M i).trace) := Draw.trace (i := b) h

theorem test (h : Exposed k Γ a b M) {T : Sq D} (ht : Has k Γ b T) :
    Draw k Γ a (fun i => (T * M i).trace) := by
  apply Draw.without_change (Draw.closeMap (P := M) h ht)
  intro i
  exact trace_mul_comm _ _

theorem words [Fintype I] [DecidableEq I] [DecidableEq D]
    (h : Exposed k Γ a b M) (hc : Copies k Γ a) (h1 : 1 ∈ Set.range M) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (c : Bundle J) (W : J → Sq D),
      Copies k Γ c ∧ Exposed k Γ c b W ∧ Set.range W = Set.range M ^ n := by
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := h1
    have he := h.pin hc i
    rw [hi] at he
    refine ⟨Unit, inferInstance, inferInstance, Bundle.empty, fun _ => 1,
      Copies.empty hc.over, constant he, ?_⟩
    ext X
    rw [pow_zero, Set.mem_one]
    exact ⟨fun ⟨_, hx⟩ => hx.symm, fun hx => ⟨(), hx.symm⟩⟩
  | succ n ih =>
    obtain ⟨J, _, _, c, W, hcop, hw, hr⟩ := ih
    refine ⟨J × I, inferInstance, inferInstance, c ⊙ₕ a,
      fun z => W z.1 * M z.2, hcop.product hc, hw.product h, ?_⟩
    rw [pow_succ, ← hr]
    ext X
    constructor
    · rintro ⟨⟨j, i⟩, rfl⟩
      exact Set.mul_mem_mul ⟨j, rfl⟩ ⟨i, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
      exact ⟨(j, i), rfl⟩

end Exposed

def normWeight : ℂ →*₀ ℂ where
  toFun z := z * star z
  map_zero' := by simp
  map_one' := by simp
  map_mul' z w := by rw [star_mul]; ring

theorem normWeight_apply (z : ℂ) : normWeight z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq]
  exact Complex.mul_conj z

variable [Fintype I] [DecidableEq I]

theorem Copies.reweight (h : Copies k Γ a) {f : I → ℂ} (hf : Draw k Γ a f)
    (φ : ℂ →*₀ ℂ) (hk : ∀ z ∈ k, φ z ∈ k) :
    ∃ Δ, Extends k Γ Δ ∧ Draw k Δ a (φ ∘ f) := by
  have ho : Over k (diagonal (φ ∘ f)) := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq]
      exact hk _ (hf.over h.over i)
    · rw [diagonal_apply_ne _ hij]
      exact k.zero_mem
  have he := Extends.power h.over (h.diagonalize hf) (PowerPoint.diagonal_map φ f) ho
  exact ⟨_, he, (h.keep he).from_diagonal (.named List.mem_cons_self)⟩

theorem Copies.norm_square (h : Copies k Γ a) {f : I → ℂ} (hf : Draw k Γ a f)
    (hk : ∀ z ∈ k, star z ∈ k) :
    ∃ Δ, Extends k Γ Δ ∧ Draw k Δ a (fun i => ((‖f i‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨Δ, he, ht⟩ := h.reweight hf normWeight (fun z hz => k.mul_mem hz (hk z hz))
  exact ⟨Δ, he, Draw.without_change ht (fun i => normWeight_apply _)⟩

end
end Holant.Measurement

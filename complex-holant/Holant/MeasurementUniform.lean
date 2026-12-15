import Holant.MeasurementJoint

/-!
# One menu and copy count for every type of a finite list

The systems may have different outer spaces, sector decompositions, groups
and physical label bundles. The same code works for the entire finite list.
Every construction is monotone under extensions retaining the old menu.
-/

namespace Holant.Measurement
noncomputable section

variable {k : Subfield ℂ} {Γ Δ : Menu}

theorem Reads.keep {B W : Type} {G : B → Type} [DecidableEq B]
    [Finite (Σ b, G b)] [Nonempty (Σ b, G b)] [DecidableEq (Σ b, G b)]
    {c : Bundle B} {w : Bundle W} {Q : (Σ b, G b) → Sq W}
    (h : Reads k Γ c w Q) (f : Extends k Γ Δ) : Reads k Δ c w Q := by
  obtain ⟨m, hc, he, ht⟩ := h
  exact ⟨m, hc.keep f, he.keep f, Draw.mono f.keep ht⟩

theorem Corners.JointAt.keep {B W J : Type} {D G : B → Type}
    [Fintype W] [Fintype J] [DecidableEq J] [Nonempty J] [Fintype B] [Nonempty B]
    [∀ b, DecidableEq (D b)] [∀ b, Fintype (D b)] [∀ b, Fintype (G b)]
    [∀ b, CommGroup (G b)] {S : Corners W D} {w : Bundle W}
    {U : ∀ b, G b → RayMatrix (D b)} {v : J → J ⊕ J → ℤ}
    (h : Corners.JointAt k Γ w S U v) (f : Extends k Γ Δ) : Corners.JointAt k Δ w S U v := by
  obtain ⟨Q, d, z, h₁, z', h₂, A, u, p, a, e, n, he, hs, hl, h₃, h₄, h₅, h₆, h₇,
    h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := h
  exact ⟨Q, d, z, h₁, z', h₂, A, u, p, a, e, n, he, hs,
    ⟨f.over, fun s => f.keep (hl.read s), fun s i => f.keep (hl.fix s i),
      fun s => f.keep (hl.triple s)⟩, h₃.keep f, h₄.keep f, h₅, h₆, h₇,
    h₈.keep f, h₉.keep f, h₁₀, h₁₁, h₁₂⟩

theorem finite_extensions {T : Type} [Fintype T] (h : Γ.over k) (R : T → Menu → Prop)
    (keep : ∀ t {Λ Θ}, R t Λ → Extends k Λ Θ → R t Θ)
    (step : ∀ t {Λ}, Extends k Γ Λ → ∃ Θ, Extends k Λ Θ ∧ R t Θ) :
    ∃ Δ, Extends k Γ Δ ∧ ∀ t, R t Δ := by
  classical
  have he (s : Finset T) : ∃ Δ, Extends k Γ Δ ∧ ∀ t ∈ s, R t Δ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Γ, ⟨.start h, List.Subset.refl _⟩, by simp⟩
    | @insert t s _ ih =>
      obtain ⟨Λ, f, hv⟩ := ih
      obtain ⟨Θ, g, hu⟩ := step t f
      refine ⟨Θ, f.trans g, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hs
      · exact hu
      · exact keep i (hv i hs) g
  obtain ⟨Δ, t, ht⟩ := he Finset.univ
  exact ⟨Δ, t, fun i => ht i (Finset.mem_univ _)⟩

variable {T : Type} [Fintype T]
  {W B I : T → Type} {D G : ∀ i, B i → Type}
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i b, DecidableEq (D i b)]
  [∀ i b, Fintype (D i b)] [∀ i b, Nonempty (D i b)] [∀ i b, Fintype (G i b)]
  [grp : ∀ i b, Group (G i b)]
  {a : ∀ i, Bundle (I i)} {w : ∀ i, Bundle (W i)} {F : ∀ i, I i → Sq (W i × W i)}

/-- The simultaneous measurement conclusion from a finite list of physical
presentations of paired ray systems. -/
theorem uniform_joint (S : ∀ i, Corners (W i) (D i)) (P : ∀ i b, RaySystem (G i b) (D i b))
    (h : ∀ i, Exposed k Γ (a i) (w i ⊙ₕ w i) (F i)) (hc : ∀ i, Copies k Γ (a i))
    (hg : Γ.over k) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (ha : ∀ i, Presents (F i) ((S i).paired (P i))) (ht : ∀ i, ∑ b, (S i).into b 1 = 1) :
    ∃ (N : ℕ) (_ : Nonempty (Index (2 * N)))
      (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ) (Δ : Menu),
      0 < N ∧ Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧
      IntegerRows (2 * N) v ∧ (∀ i b, Fintype.card (G i b) ∣ N) ∧ Extends k Γ Δ ∧
      ∀ i, ∃ (cg : ∀ b, CommGroup (G i b)), (∀ b, (cg b).toGroup = grp i b) ∧
        Corners.JointAt k Δ (w i) (S i) (fun b => (P i b).U) v := by
  let N := ∏ i, ∏ b, Fintype.card (G i b)
  have hn : 0 < N := Finset.prod_pos fun i _ => Finset.prod_pos fun _ _ => Fintype.card_pos
  have hd (i : T) (b : B i) : Fintype.card (G i b) ∣ N :=
    dvd_trans (Finset.dvd_prod_of_mem (fun b => Fintype.card (G i b)) (Finset.mem_univ b))
      (Finset.dvd_prod_of_mem (fun j => ∏ b, Fintype.card (G j b)) (Finset.mem_univ i))
  have hq' : 0 < 2 * N := by omega
  let hi : Nonempty (Index (2 * N)) := ⟨(0, ⟨0, hq'⟩)⟩
  obtain ⟨v, hv⟩ := exists_integer_rows hq'
  let R (i : T) (Λ : Menu) :=
    ∃ (cg : ∀ b, CommGroup (G i b)), (∀ b, (cg b).toGroup = grp i b) ∧
      Corners.JointAt k Λ (w i) (S i) (fun b => (P i b).U) v
  have keep (i : T) {Λ Θ} (h : R i Λ) (f : Extends k Λ Θ) : R i Θ := by
    obtain ⟨cg, h₁, h₂⟩ := h
    exact ⟨cg, h₁, h₂.keep f⟩
  have step (i : T) {Λ} (f : Extends k Γ Λ) : ∃ Θ, Extends k Λ Θ ∧ R i Θ := by
    obtain ⟨cg, h₁, Θ, g, hm⟩ := (S i).joint (P i) ((h i).keep f) ((hc i).keep f)
      (hq.later f.reach) hk (ha i) (ht i) (hd i) hv
    exact ⟨Θ, g, cg, h₁, hm⟩
  obtain ⟨Δ, f, hf⟩ := finite_extensions hg R keep step
  exact ⟨N, hi, v, Δ, hn, copy_count N, hv, hd, f, hf⟩

end
end Holant.Measurement

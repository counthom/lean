import Holant.MeasurementReadout

/-!
# Both measurements with the sector kept variable

An arbitrary presentation of the paired letters, including repetitions
and unused labels, suffices. One common extension names the refined sector
test, both matched spaces, and the two exact alphabets. The diagrams
reading the sector of a line are available in that same extension.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

theorem RaySystem.conjugation_sum {G D : Type} [Fintype G] [CommGroup G]
    [Fintype D] [DecidableEq D] [Nonempty D] (P : RaySystem G D) (h : G) :
    conjugation (P.U h) = ∑ g, (P.omega h g : ℂ) • P.mixedGate g := by
  apply super_ext
  intro X
  rw [conjugation_apply, sum_act]
  change P.conjugate h X = _
  rw [P.conjugate_expansion, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro g _
  rw [← asEnd_apply, asEnd_smul, asEnd_apply, P.mixedGate_act, LinearMap.smul_apply]

namespace Corners
variable {W B J I : Type} {D G : B → Type}
  [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype B] [Nonempty B] [∀ b, DecidableEq (D b)] [∀ b, Fintype (D b)]
  [∀ b, Nonempty (D b)] [∀ b, Fintype (G b)]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {w : Bundle W} {F : I → Sq (W × W)}
  (S : Corners W D)

section Abelian
variable [∀ b, CommGroup (G b)] (P : ∀ b, RaySystem (G b) (D b))

omit [Fintype B] [Nonempty B] in
theorem matrixSpace_conjugation (b : B) (h : G b) :
    S.matrixSpace.into b (conjugation ((P b).U h)) =
      ∑ g, ((P b).omega h g : ℂ) • S.mixed P ⟨b, g⟩ := by
  rw [(P b).conjugation_sum, S.matrixSpace.into_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [S.matrixSpace.into_smul, S.mixed_eq]

/-- Joint conclusion for a prescribed code and a disjoint-union alphabet. -/
def JointAt (k : Subfield ℂ) (Δ : Menu) (w : Bundle W) (S : Corners W D)
    (U : ∀ b, G b → RayMatrix (D b)) (v : J → J ⊕ J → ℤ) : Prop :=
  ∃ (Q : ∀ b, RaySystem (G b) (D b)) (_ : DecidableEq B)
    (_ : Nonempty (Σ b, G b)) (_ : DecidableEq (Σ b, G b))
    (_ : Nonempty (Σ b, J → G b)) (_ : DecidableEq (Σ b, J → G b))
    (A : Type) (_ : Fintype A) (_ : DecidableEq A) (u : Bundle A) (e : A ≃ (J → W))
    (n : ℕ),
    (∀ b, (Q b).U = U b) ∧ Sites w u e ∧
    Labels k Δ n w (fun b => S.into b 1) ∧
    NamedLines k Δ (ends w) (S.mixed Q) ∧ Reads k Δ (label B n) (ends w) (S.mixed Q) ∧
    PartialResolution (S.mixed Q) ∧ (∑ x, S.mixed Q x) = ∑ b, S.matrixSpace.into b 1 ∧
    (∀ b h, S.matrixSpace.into b (conjugation ((Q b).U h)) =
      ∑ g, ((Q b).omega h g : ℂ) • S.mixed Q ⟨b, g⟩) ∧
    NamedLines k Δ (u ⊙ₕ u) (S.aligned Q e v) ∧
    Reads k Δ (label B n) (u ⊙ₕ u) (S.aligned Q e v) ∧ PartialResolution (S.aligned Q e v) ∧
    (∑ x, S.aligned Q e v x) = ∑ b, (S.replicas (doubles e)).into b 1 ∧
    ∀ x g, Commute (S.aligned Q e v x)
      ((S.replicas (doubles e)).into x.1 (tensor (fun _ : J ⊕ J => ((Q x.1).U g).val)))

def Joint (k : Subfield ℂ) (Γ : Menu) (w : Bundle W) (S : Corners W D)
    (U : ∀ b, G b → RayMatrix (D b)) (v : J → J ⊕ J → ℤ) : Prop :=
  ∃ Δ, Extends k Γ Δ ∧ JointAt k Δ w S U v

theorem joint_abelian [Fintype I] [DecidableEq I] (h : Exposed k Γ a (w ⊙ₕ w) F)
    (hc : Copies k Γ a) (ha : Presents F (S.paired P)) (ht : ∑ b, S.into b 1 = 1)
    {N : ℕ} {v : J → J ⊕ J → ℤ} (hn : ∀ b, Fintype.card (G b) ∣ N)
    (hv : IntegerRows (2 * N) v) : Joint k Γ w S (fun b => (P b).U) v := by
  classical
  obtain ⟨b⟩ := ‹Nonempty B›
  let : Nonempty (Σ b, G b) := ⟨⟨b, 1⟩⟩
  let : Nonempty (Σ b, J → G b) := ⟨⟨b, 1⟩⟩
  obtain ⟨Λ, m, f, hm, hc', hp⟩ := S.mixed_alphabet P h hc ha
  obtain ⟨Ω, g, hd⟩ := S.reciprocal_exposed P hp hc'
  have hi := S.full_identity P (hp.keep g) (hc'.keep g) hd ht
  obtain ⟨Θ, n, r, hl⟩ := S.sector_labels P (hp.keep g) (hc'.keep g) hd ht
  obtain ⟨A, u, e, hs⟩ := Sites.exists_sites w J
  let : Finite A := u.finite
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨Δ, t, hu⟩ := S.aligned_name P (hp.keep (g.trans r)) (hc'.keep (g.trans r))
    (Draw.mono r.keep hi) (Draw.mono r.keep hd) hs hn hv
  have hh := g.trans (r.trans t)
  have hm' := hm.keep hh
  have hl' : Labels k Δ n w (fun b => S.into b 1) :=
    ⟨t.over, fun s => t.keep (hl.read s), fun s i => t.keep (hl.fix s i),
      fun s => t.keep (hl.triple s)⟩
  exact ⟨Δ, f.trans hh, P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    A, inferInstance, inferInstance, u, e, n, fun _ => rfl, hs, hl', hm',
    S.mixed_read P hl' hm', S.mixed_partial P, S.mixed_sum P, S.matrixSpace_conjugation P,
    hu, S.aligned_read P hs (Draw.mono (r.trans t).keep hi) hl' hn hv hu,
    S.aligned_resolution P e hn hv, S.aligned_total P e hn hv, S.aligned_commute P e hv⟩

end Abelian

variable [grp : ∀ b, Group (G b)] (P : ∀ b, RaySystem (G b) (D b))

theorem joint [Fintype I] [DecidableEq I] (h : Exposed k Γ a (w ⊙ₕ w) F)
    (hc : Copies k Γ a) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (ha : Presents F (S.paired P)) (ht : ∑ b, S.into b 1 = 1)
    {N : ℕ} {v : J → J ⊕ J → ℤ} (hn : ∀ b, Fintype.card (G b) ∣ N)
    (hv : IntegerRows (2 * N) v) :
    ∃ (cg : ∀ b, CommGroup (G b)), (∀ b, (cg b).toGroup = grp b) ∧
      Joint k Γ w S (fun b => (P b).U) v := by
  let cg : ∀ b, CommGroup (G b) :=
    fun b => { grp b with mul_comm := S.abelian P h hc hq hk ha b }
  exact ⟨cg, fun _ => rfl, S.joint_abelian P h hc ha ht hn hv⟩

end Corners
end
end Holant.Measurement

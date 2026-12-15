import Holant.MeasurementImages
import Holant.MeasurementExclusions

/-!
# The two legal reorderings

An exposed central projection on matrix space has four slots. Permuting
them in two ways yields the paired gate and the Kraus map. On the latter
a further permutation implements the adjoint, leaving all labels unchanged.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {I J D : Type} {k : Subfield ℂ} {Γ : Menu}
variable {a : Bundle J} {b : Bundle D}

def bothOrders {B : Type} [Fintype B] (M : J → Sq B) : J × J → Sq B :=
  fun p => M p.1 * (M p.2)ᴴ

namespace Exposed

theorem scale {c : ℂ} {M : J → Sq D} (h : Exposed k Γ a b M) (hc : c ∈ k) :
    Exposed k Γ a b (fun j => c • M j) := Draw.scale _ hc h

variable {P : J → Super D D}

theorem shuffle_order (h : Exposed k Γ a (ends b) P) :
    Exposed k Γ a (ends b) (fun j => shuffle (P j)) := by
  unfold Exposed ends at h ⊢
  rw [Bundle.dual_pair, Bundle.dual_dual] at h ⊢
  let e := (Bundle.Perm.assoc b b.dual (b.dual ⊙ₕ b)).trans
    ((Bundle.Perm.prod (.refl b) (((Bundle.Perm.assoc b.dual b.dual b).symm.trans
      (.prod (.comm b.dual b.dual) (.refl b))).trans (.assoc b.dual b.dual b))).trans
      (.symm (.assoc b b.dual (b.dual ⊙ₕ b))))
  exact Draw.perm (.prod (.refl _) e) h

theorem paired_order (h : Exposed k Γ a (ends b) P) :
    Exposed k Γ a (b ⊙ₕ b) (fun j => realigned (P j)) := by
  unfold Exposed ends at h ⊢
  rw [Bundle.dual_pair, Bundle.dual_dual] at h
  rw [Bundle.dual_pair]
  let e := (Bundle.Perm.assoc b b.dual (b ⊙ₕ b.dual)).trans
    ((Bundle.Perm.prod (.refl b) (((Bundle.Perm.assoc b.dual b b.dual).symm.trans
      (.prod (.comm b.dual b) (.refl b.dual))).trans (.assoc b b.dual b.dual))).trans
      (.symm (.assoc b b (b.dual ⊙ₕ b.dual))))
  exact Draw.perm (.prod (.refl _) e)
    (Draw.perm (.prod (.refl _) (.prod (.refl _) (.comm _ _))) h)

theorem super_adjoint (h : Exposed k Γ a (ends b) P)
    (hs : ∀ t i j r s, star (P t (j,i) (s,r)) = P t (i,j) (r,s)) :
    Exposed k Γ a (ends b) (fun t => (P t)ᴴ) := by
  unfold Exposed ends at h ⊢
  rw [Bundle.dual_pair, Bundle.dual_dual] at h ⊢
  have ht := Draw.perm (.prod (.refl _) (.comm _ _)) h
  apply Draw.without_change
    (Draw.perm (.prod (.refl _) (.prod (.comm _ _) (.comm _ _))) ht)
  rintro ⟨t, ⟨i,j⟩, ⟨r,s⟩⟩
  exact (hs t s r j i).symm

variable [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]

theorem joint_words {M : J → Sq D} (h : Exposed k Γ a b M)
    (ha : Exposed k Γ a b (fun j => (M j)ᴴ)) (hc : Copies k Γ a) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) (h1 : 1 ∈ Set.range M) :
    WordTests (Set.range (bothOrders M)) {T | Has k Γ b T} ∧
    (∀ j, M j ∈ Set.range (bothOrders M)) ∧ (∀ j, (M j)ᴴ ∈ Set.range (bothOrders M)) := by
  have hf : Exposed k Γ (a ⊙ₕ a) b (bothOrders M) := h.product ha
  obtain ⟨j, hj⟩ := h1
  have hm (r : J) : M r ∈ Set.range (bothOrders M) := by
    exact ⟨(r, j), by rw [bothOrders, hj, conjTranspose_one, Matrix.mul_one]⟩
  have hn (r : J) : (M r)ᴴ ∈ Set.range (bothOrders M) :=
    ⟨(j, r), by rw [bothOrders, hj, Matrix.one_mul]⟩
  refine ⟨hf.word_tests_adjoint (hc.product hc) hq hk (hj ▸ hm j) ?_, hm, hn⟩
  intro t
  have he : (bothOrders M t)ᴴ = bothOrders M t.swap := by
    simp only [bothOrders, Prod.fst_swap, Prod.snd_swap, conjTranspose_mul,
      conjTranspose_conjTranspose]
  rw [he]
  exact hf.pin (hc.product hc) _

end Exposed
end
end Holant.Measurement

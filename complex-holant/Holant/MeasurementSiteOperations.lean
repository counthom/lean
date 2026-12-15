import Holant.MeasurementSites

/-!
# Operations on selected slots

Extracting two label coordinates, tensoring with identities and exchanging
two physical coordinates all preserve exposure. A paired gate admits
every signed power, since exchange gives its inverse.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {I A B C D J : Type} {k : Subfield ℂ} {Γ : Menu}
variable {t : Bundle I} {a : Bundle A} {b : Bundle D} {c : Bundle B}

theorem paired_permutation (u : Bundle A) (v : Bundle B) (w : Bundle C) (d : Bundle D) :
    Bundle.Perm ((u ⊙ₕ v) ⊙ₕ (w ⊙ₕ d)) ((u ⊙ₕ w) ⊙ₕ (v ⊙ₕ d))
      (Equiv.prodProdProdComm A B C D) :=
  (Bundle.Perm.assoc u v (w ⊙ₕ d)).trans
    ((Bundle.Perm.prod (.refl u) (((Bundle.Perm.assoc v w d).symm.trans
      (.prod (.comm v w) (.refl d))).trans (.assoc w v d))).trans
      (.symm (.assoc u w (v ⊙ₕ d))))

namespace Exposed

theorem on_slots {F : I → Sq B} (h : Exposed k Γ t c F)
    {e : A ≃ B} (p : Bundle.Perm a c e) :
    Exposed k Γ t a (fun x => (F x).submatrix e e) :=
  Draw.perm (.prod (.refl _) (.prod p.symm (perm_dual p.symm))) h

theorem on_labels {F : B → Sq D} (h : Exposed k Γ c b F)
    {e : A ≃ B} (p : Bundle.Perm a c e) :
    Exposed k Γ a b (fun x => F (e x)) :=
  Draw.perm (.prod p.symm (.refl _)) h

theorem fixed [Fintype I] [DecidableEq I] {M : Sq D} (ht : Copies k Γ t)
    (hu : Has k Γ b M) : Exposed k Γ t b (fun _ => M) := by
  apply Draw.without_change (.pair (ht.ones true) hu)
  exact fun _ => one_mul _

variable [Fintype D] [DecidableEq D] {U : I → RayMatrix D}

theorem paired_inverse (h : Exposed k Γ t (b ⊙ₕ b) (fun x => gateOf (U x))) :
    Exposed k Γ t (b ⊙ₕ b) (fun x => gateOf (U x)⁻¹) := by
  apply Draw.without_change (h.on_slots (.comm _ _))
  rintro ⟨x, ⟨i,j⟩, ⟨p,q⟩⟩
  simp only [gateOf, inv_inv, submatrix_apply, kroneckerMap_apply]
  exact mul_comm _ _

variable [Fintype I] [DecidableEq I]

theorem paired_power (h : Exposed k Γ t (b ⊙ₕ b) (fun x => gateOf (U x)))
    (hc : Copies k Γ t) (ht : Has k Γ b 1) (n : ℕ) :
    Exposed k Γ t (b ⊙ₕ b) (fun x => gateOf (U x ^ n)) := by
  induction n with
  | zero =>
    simp only [pow_zero, gateOf, inv_one, Units.val_one]
    exact fixed hc (Draw.tensorMap ht ht)
  | succ n ih =>
    have he (x : I) : gateOf (U x ^ (n + 1)) = gateOf (U x ^ n) * gateOf (U x) := by
      rw [gateOf, gateOf, gateOf, ← mul_kronecker_mul, ← Units.val_mul, ← Units.val_mul,
        ← inv_pow (U x) n, ← pow_succ, ← pow_succ, inv_pow]
    simp_rw [he]
    exact ih.mul h hc

theorem paired_zpow (h : Exposed k Γ t (b ⊙ₕ b) (fun x => gateOf (U x)))
    (hc : Copies k Γ t) (ht : Has k Γ b 1) (n : ℤ) :
    Exposed k Γ t (b ⊙ₕ b) (fun x => gateOf (U x ^ n)) := by
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact h.paired_power hc ht n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (h.paired_power hc ht (n+1)).paired_inverse

end Exposed

/-- Two chosen coordinates in two independent tuples remain exposed on
the entire tuple labels. -/
theorem Sites.extract [DecidableEq I] {e : A ≃ (J → I)}
    (h : Sites t a e) (hc : Copies k Γ t) (i : J)
    {F : I × I → Sq D} (hf : Exposed k Γ (t ⊙ₕ t) b F) :
    Exposed k Γ (a ⊙ₕ a) b (fun x => F (e x.1 i, e x.2 i)) := by
  obtain ⟨B, u, f, hr, hp, hw, _⟩ := h.split i
  classical
  let : Finite B := u.finite
  let : Fintype B := Fintype.ofFinite B
  have ht := hr.copies hc
  have he := (hp.prod hp).trans (paired_permutation t u t u)
  have hg := (hf.lift_left (ht.product ht)).on_labels he
  apply Draw.without_change hg
  rintro ⟨⟨x, y⟩, z⟩
  change F ((f x).1, (f y).1) z.1 z.2 = _
  rw [hw, hw]

end
end Holant.Measurement

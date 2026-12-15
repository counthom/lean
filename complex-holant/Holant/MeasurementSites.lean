import Holant.MeasurementMixed

/-!
# Signed bundles of equally oriented slots

The type of states of many slots is a nested product. The decoding to a
function space here is a proof device. The structural permutation in
`Sites.split` witnesses a legal move of any chosen slot to the front.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {I J D A B : Type} {k : Subfield ℂ} {Γ : Menu}
variable {a : Bundle A} {b : Bundle D} {c : Bundle B}

inductive Repeated (b : Bundle D) : {A : Type} → Bundle A → Prop
  | empty : Repeated b Bundle.empty
  | single : Repeated b b
  | pair {A B : Type} {a : Bundle A} {c : Bundle B} :
      Repeated b a → Repeated b c → Repeated b (a ⊙ₕ c)

theorem Repeated.identity [d : DecidableEq D] (h : Repeated b a) (ht : Has k Γ b 1)
    [da : DecidableEq A] : Has k Γ a 1 := by
  revert da
  induction h with
  | empty =>
    intro da
    apply Draw.without_change (.pair (Draw.scalar 1 k.one_mem) (Draw.scalar 1 k.one_mem))
    rintro ⟨⟨⟩, ⟨⟩⟩
    simp
  | single =>
    intro da
    rw [Subsingleton.elim da d]
    exact ht
  | @pair R S u v _ _ hr hs =>
    classical
    intro da
    have hu : Has k Γ (u ⊙ₕ v) ((1 : Sq R) ⊗ₖ (1 : Sq S)) := Draw.tensorMap hr hs
    rw [one_kronecker_one] at hu
    apply Draw.without_change hu
    intro z
    simp [Matrix.one_apply]

theorem Copies.change_decidable {d d' : DecidableEq A} (h : @Copies k Γ A d a) :
    @Copies k Γ A d' a := Subsingleton.elim d d' ▸ h

theorem Repeated.copies [DecidableEq D] (h : Repeated b a) (ht : Copies k Γ b)
    [da : DecidableEq A] : Copies k Γ a := by
  revert da
  induction h with
  | empty => exact (Copies.empty ht.over).change_decidable
  | single => exact ht.change_decidable
  | @pair R S u v _ _ hr hs =>
    classical
    exact (Copies.product hr hs).change_decidable

/-- Each opening singles out the requested coordinate and leaves all others
in the second bundle. The two equivalences are related by these conditions. -/
structure Sites (b : Bundle D) (a : Bundle A) (e : A ≃ (J → D)) : Prop where
  repeated : Repeated b a
  split : ∀ i : J, ∃ (B : Type) (c : Bundle B) (f : A ≃ D × B),
    Repeated b c ∧ Bundle.Perm a (b ⊙ₕ c) f ∧ (∀ x, (f x).1 = e x i) ∧
    ∀ x y, (f x).2 = (f y).2 ↔ ∀ j, j ≠ i → e x j = e y j

namespace Sites
variable {e : A ≃ (J → D)} (h : Sites b a e)
include h

theorem rename (w : J ≃ I) : Sites b a (e.trans (w.arrowCongr (Equiv.refl D))) := by
  refine ⟨h.repeated, ?_⟩
  intro i
  obtain ⟨B, c, f, hr, hp, hf, he⟩ := h.split (w.symm i)
  refine ⟨B, c, f, hr, hp, hf, fun x y => ?_⟩
  rw [he]
  refine ⟨fun h j hj => h (w.symm j) (w.symm.injective.ne hj), ?_⟩
  intro h j hj
  have hn : w j ≠ i := fun hz => hj (by rw [← hz, w.symm_apply_apply])
  simpa using h (w j) hn

def addEquiv (e : A ≃ (J → D)) : D × A ≃ (Option J → D) :=
  ((Equiv.refl D).prodCongr e).trans
    (Equiv.piOptionEquivProd (α := J) (β := fun _ => D)).symm

theorem add : Sites b (b ⊙ₕ a) (addEquiv e) := by
  refine ⟨.pair .single h.repeated, ?_⟩
  intro i
  cases i with
  | none =>
    refine ⟨A, a, Equiv.refl _, h.repeated, .refl _, fun _ => rfl, fun x y => ?_⟩
    constructor
    · intro he j hj
      cases j with
      | none => exact (hj rfl).elim
      | some j => exact congrArg (fun z => e z j) he
    · intro hs
      exact e.injective (funext fun j => hs (some j) (by simp))
  | some i =>
    obtain ⟨B, c, f, hr, hp, hf, he⟩ := h.split i
    have ht := ((Bundle.Perm.prod (.refl b) hp).trans (.symm (.assoc b b c))).trans
      ((Bundle.Perm.prod (.comm b b) (.refl c)).trans (.assoc b b c))
    refine ⟨D × B, b ⊙ₕ c, _, .pair .single hr, ht, fun x => hf _, fun x y => ?_⟩
    change (x.1, (f x.2).2) = (y.1, (f y.2).2) ↔ _
    rw [Prod.mk.injEq, he]
    constructor
    · rintro ⟨h₁, h₂⟩ j hj
      cases j with
      | none => exact h₁
      | some j => exact h₂ j (fun hz => hj (congrArg some hz))
    · intro hs
      exact ⟨hs none (by simp), fun j hj => hs (some j) (by simpa using hj)⟩

omit h in
theorem exists_sites (b : Bundle D) (J : Type) [Finite J] :
    ∃ (A : Type) (a : Bundle A) (e : A ≃ (J → D)), Sites b a e := by
  induction J using Finite.induction_empty_option with
  | of_equiv w ih =>
    obtain ⟨A, a, e, h⟩ := ih
    exact ⟨A, a, _, h.rename w⟩
  | h_empty =>
    exact ⟨Unit, .empty, Equiv.ofUnique _ _, .empty, fun i => nomatch i⟩
  | h_option ih =>
    obtain ⟨A, a, e, h⟩ := ih
    exact ⟨D × A, b ⊙ₕ a, _, h.add⟩

end Sites

theorem perm_dual {e : A ≃ B} (h : Bundle.Perm a c e) : Bundle.Perm a.dual c.dual e := by
  induction h with
  | refl => exact .refl _
  | comm => exact .comm _ _
  | assoc => exact .assoc _ _ _
  | unit => exact .unit _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ig => exact .trans ih ig
  | prod _ _ ih ig => exact .prod ih ig

theorem identity_from_pair [Fintype D] [DecidableEq D] [Nonempty D]
    (h : Has k Γ (b ⊙ₕ b) 1) : Has k Γ b 1 := by
  have hd : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp := Draw.trace (i := b) (Draw.interchange h)
  apply Draw.without_change (Draw.scale _ (k.inv_mem (natCast_mem k (Fintype.card D))) hp)
  rintro ⟨x, y⟩
  simp [Matrix.one_apply, hd]

end
end Holant.Measurement

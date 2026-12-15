import Holant.MeasurementTables

/-!
# Copying tuple labels by actual wire diagrams

A finite tuple of exposed labels has its own pin and copy diagrams. Its
slots remain separate physical wires. This section does not introduce a
new atomic type for the tuple. Either orientation can be selected.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {I J A : Type} {k : Subfield ℂ} {Γ Δ : Menu}

def signedBundle (a : Bundle I) (s : Bool) : Bundle I := if s then a else a.dual

@[simp] theorem signedBundle_true (a : Bundle I) : signedBundle a true = a := rfl
@[simp] theorem signedBundle_false (a : Bundle I) : signedBundle a false = a.dual := rfl

theorem signedBundle_prod (a : Bundle I) (b : Bundle J) (s : Bool) :
    signedBundle (a ⊙ₕ b) s = signedBundle a s ⊙ₕ signedBundle b s := by cases s <;> rfl

def pinFn [DecidableEq I] (i : I) (j : I) : ℂ := if i = j then 1 else 0
def copyFn [DecidableEq I] (z : I × I × I) : ℂ :=
  if z.1 = z.2.1 ∧ z.1 = z.2.2 then 1 else 0

/-- All data required to treat a possibly composite label bundle classically. -/
structure Copies (k : Subfield ℂ) (Γ : Menu) {I : Type} [DecidableEq I] (a : Bundle I) : Prop where
  over : Γ.over k
  pin : ∀ s i, Draw k Γ (signedBundle a s) (pinFn i)
  copy : ∀ r s t, Draw k Γ (signedBundle a r ⊙ₕ signedBundle a s ⊙ₕ signedBundle a t) copyFn

namespace Copies
variable [DecidableEq I] [DecidableEq J] {a : Bundle I} {b : Bundle J}

omit [DecidableEq I] in
theorem signedLabel [Fintype I] [Nonempty I] (n : ℕ) (s : Bool) :
    signedBundle (label I n) s = Bundle.atom I n s := by cases s <;> rfl

theorem atom [Fintype I] [Nonempty I] {c : Bundle A} {p : I → Sq A} {n : ℕ}
    (h : Labels k Γ n c p) : Copies k Γ (label I n) where
  over := h.over
  pin s i := by
    rw [signedLabel]
    convert h.pinDraw s i using 1
    funext j
    simp [pinFn]
  copy r s t := by
    rw [signedLabel, signedLabel, signedLabel]
    convert h.copyDraw r s t using 1
    funext z
    simp [copyFn]

theorem keep (h : Copies k Γ a) (e : Extends k Γ Δ) : Copies k Δ a where
  over := e.over
  pin s i := Draw.mono e.keep (h.pin s i)
  copy r s t := Draw.mono e.keep (h.copy r s t)

theorem product (h : Copies k Γ a) (g : Copies k Γ b) : Copies k Γ (a ⊙ₕ b) where
  over := h.over
  pin s i := by
    rw [signedBundle_prod]
    apply Draw.without_change (.pair (h.pin s i.1) (g.pin s i.2))
    rintro ⟨x, y⟩
    obtain ⟨i, j⟩ := i
    by_cases hi : i = x <;> by_cases hj : j = y <;> simp [pinFn, hi, hj]
  copy r s t := by
    simp only [signedBundle_prod]
    let x := signedBundle a s
    let y := signedBundle a t
    let u := signedBundle b s
    let v := signedBundle b t
    let e := (Bundle.Perm.assoc x y (u ⊙ₕ v)).trans
      ((Bundle.Perm.prod (.refl x) (((Bundle.Perm.assoc y u v).symm.trans
        (.prod (.comm y u) (.refl v))).trans (.assoc u y v))).trans
        (.symm (.assoc x u (y ⊙ₕ v))))
    have he := Draw.interchange (Draw.pair (h.copy r s t) (g.copy r s t))
    apply Draw.without_change (Draw.perm (.prod (.refl _) e) he)
    rintro ⟨⟨i,j⟩,⟨x,u⟩,⟨y,v⟩⟩
    change copyFn (i,x,y) * copyFn (j,u,v) = copyFn ((i,j),(x,u),(y,v))
    have hc (p q : Prop) [Decidable p] [Decidable q] :
        (if p then (1 : ℂ) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
      by_cases hp : p <;> simp [hp]
    simp only [copyFn, Prod.mk.injEq, hc]
    simp [and_and_and_comm]

variable [Fintype I]

theorem ones (h : Copies k Γ a) (s : Bool) : Draw k Γ (signedBundle a s) (fun _ => 1) := by
  apply Draw.without_change (Draw.trace (i := a) (h.copy s true false))
  intro i
  simp [copyFn]

theorem equality (h : Copies k Γ a) (r s : Bool) :
    Draw k Γ (signedBundle a r ⊙ₕ signedBundle a s) (fun p => (1 : Sq I) p.1 p.2) := by
  have he := Draw.perm (.symm (.assoc _ _ _)) (h.copy r s false)
  apply Draw.without_change (Draw.applyRight (a := a) he (h.ones true))
  rintro ⟨i,j⟩
  change (∑ z, copyFn (i,j,z) * 1) = _
  by_cases hij : i = j <;> simp [copyFn, hij, one_apply]

theorem diagonalize (h : Copies k Γ a) {f : I → ℂ} (hf : Draw k Γ a f) :
    Has k Γ a (diagonal f) := by
  have he := Draw.perm (.symm (.assoc _ _ _)) (h.copy true false false)
  apply Draw.without_change (Draw.applyRight (a := a) he hf)
  rintro ⟨i,j⟩
  change (∑ z, copyFn (i,j,z) * f z) = diagonal f i j
  by_cases hij : i = j <;> simp [copyFn, hij]

theorem from_diagonal (h : Copies k Γ a) {f : I → ℂ} (hf : Has k Γ a (diagonal f)) :
    Draw k Γ a f := by
  apply Draw.without_change (Draw.applyRight (a := a) hf (h.ones true))
  intro i
  simp [diagonal_apply]

theorem linearize (h : Copies k Γ a) {M : Sq I}
    (hm : Draw k Γ (a ⊙ₕ a) (fun z => M z.1 z.2)) : Has k Γ a M := by
  apply Draw.without_change (Draw.join (i := a.dual)
    (by rw [Bundle.dual_dual]; exact hm) (h.equality false false))
  rintro ⟨i,j⟩
  change (M * 1) i j = M i j
  rw [Matrix.mul_one]

theorem unlinearize (h : Copies k Γ a) {M : Sq I} (hm : Has k Γ a M) :
    Draw k Γ (a ⊙ₕ a) (fun z => M z.1 z.2) := by
  apply Draw.without_change (Draw.join (i := a) hm (h.equality true true))
  rintro ⟨i,j⟩
  change (M * 1) i j = M i j
  rw [Matrix.mul_one]

theorem transpose (h : Copies k Γ a) {M : Sq I} (hm : Has k Γ a M) : Has k Γ a Mᵀ :=
  h.linearize (.perm (.comm _ _) (h.unlinearize hm))

theorem row (h : Copies k Γ a) {M : Sq I} (hm : Has k Γ a M) (i : I) :
    Draw k Γ a (M i) := by
  apply Draw.without_change
    (Draw.applyLeft (a := a) (h.pin false i) (h.unlinearize hm))
  intro j
  simp [pinFn]

end Copies
end
end Holant.Measurement

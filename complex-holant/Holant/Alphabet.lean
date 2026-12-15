import Holant.Criterion

/-!
# Copied alphabets on arbitrary bundles

The structure is a *proof of wiring* for ternary equality and pins, in
every orientation. In particular it cannot be attached to a physical
type on the basis of its dimension. It is closed under tensor products.
-/
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C}
  {Γ Δ : Menu} {k : Subfield ℂ}

def Bundle.side (a : Bundle A) (s : Bool) : Bundle A := if s then a else a.dual

@[simp] theorem Bundle.side_t (a : Bundle A) : a.side true = a := rfl
@[simp] theorem Bundle.side_f (a : Bundle A) : a.side false = a.dual := rfl

theorem Bundle.side_dual (a : Bundle A) (s) : a.dual.side s = a.side (!s) := by
  cases s <;> simp

theorem Bundle.side_pair (a : Bundle A) (b : Bundle B) (s) :
    (a ⊙ₕ b).side s = a.side s ⊙ₕ b.side s := by cases s <;> rfl

def delta (i j : I) : ℂ := if i = j then 1 else 0
def trip (i : I × I × I) : ℂ := if i.1 = i.2.1 ∧ i.1 = i.2.2 then 1 else 0

theorem delta_pair (i j : A × B) : delta i j = delta i.1 j.1 * delta i.2 j.2 := by
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  by_cases a : i = j <;> by_cases b : u = v <;> simp [delta,a,b]

theorem trip_pair (i j l : A × B) :
    trip (i,j,l) = trip (i.1,j.1,l.1) * trip (i.2,j.2,l.2) := by
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  rcases l with ⟨l,w⟩
  simp only [trip,Prod.mk.injEq]
  split_ifs <;> simp_all <;> grind

structure Alphabet (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : Prop where
  pin : ∀ s i, Draw k Γ (a.side s) (delta i)
  copy : ∀ r s t, Draw k Γ (a.side r ⊙ₕ a.side s ⊙ₕ a.side t) trip

theorem Labels.alphabet [Fintype I] [Nonempty I] {n} {p : I → Sq A}
    (h : Labels k Γ n a p) : Alphabet k Γ (label I n) := by
  have he (s) : (label I n).side s = Bundle.atom I n s := by cases s <;> rfl
  constructor
  · intro s i
    rw [he]
    exact h.pinDraw s i
  · intro r s t
    rw [he,he,he]
    exact h.copyDraw r s t

namespace Alphabet

theorem empty : Alphabet k Γ .empty := by
  have h : Draw k Γ Bundle.empty (fun _ => 1) := .scalar _ (one_mem _)
  have he (s) : Bundle.empty.side s = .empty := by cases s <;> rfl
  constructor
  · intro s i
    rw [he]
    exact h.without_change fun j => by simp [delta]
  · intro r s t
    rw [he,he,he]
    exact (h.pair (h.pair h)).without_change fun z => by simp [trip]

theorem keep (h : Alphabet k Γ a) (e : Extends k Γ Δ) : Alphabet k Δ a :=
  ⟨fun s i => Draw.mono e.keep (h.pin s i),fun r s t => Draw.mono e.keep (h.copy r s t)⟩

theorem dual (h : Alphabet k Γ a) : Alphabet k Γ a.dual := by
  constructor
  · intro s i
    rw [Bundle.side_dual]
    exact h.pin _ _
  · intro r s t
    simp only [Bundle.side_dual]
    exact h.copy _ _ _

theorem pair (h : Alphabet k Γ a) (g : Alphabet k Γ b) : Alphabet k Γ (a ⊙ₕ b) := by
  constructor
  · intro s i
    rw [Bundle.side_pair]
    exact ((h.pin s i.1).pair (g.pin s i.2)).without_change fun j => (delta_pair i j).symm
  · intro r s t
    simp only [Bundle.side_pair]
    have e := Draw.interchange ((h.copy r s t).pair (g.copy r s t))
    let σ := (Bundle.Perm.assoc (a.side s) (a.side t) (b.side s ⊙ₕ b.side t)).trans
      ((Bundle.Perm.prod (.refl _) (((Bundle.Perm.assoc (a.side t) (b.side s)
        (b.side t)).symm.trans (.prod (.comm _ _) (.refl _))).trans (.assoc _ _ _))).trans
        (.symm (.assoc _ _ _)))
    apply Draw.without_change (.perm (.prod (.refl _) σ) e)
    exact fun z => (trip_pair z.1 z.2.1 z.2.2).symm

theorem ones [Fintype A] (h : Alphabet k Γ a) : Draw k Γ a (fun _ => 1) := by
  apply Draw.without_change (Draw.trace (i := a) (h.copy true true false))
  intro i
  simp [trip]

theorem two [Fintype A] (h : Alphabet k Γ a) (s t) :
    Draw k Γ (a.side s ⊙ₕ a.side t) (fun z => delta z.1 z.2) := by
  apply Draw.without_change (Draw.applyLeft (a := a) h.dual.ones (h.copy true s t))
  rintro ⟨i,j⟩
  simp [trip,delta,ite_and]

theorem wire [Fintype A] [DecidableEq A] (h : Alphabet k Γ a) : Has k Γ a 1 :=
  (h.two true false).without_change fun _ => by simp [delta,one_apply]

end Alphabet

theorem Draw.reverse [Fintype A] (ha : Alphabet k Γ a) {x : A → ℂ}
    (h : Draw k Γ a x) : Draw k Γ a.dual x := by
  apply Draw.without_change (Draw.applyRight (a := a) (ha.two false false) h)
  intro j
  simp [delta]

theorem Draw.diagonal [Fintype A] [DecidableEq A] (ha : Alphabet k Γ a) {x : A → ℂ}
    (h : Draw k Γ a x) : Has k Γ a (Matrix.diagonal x) := by
  apply Draw.without_change (Draw.applyRight (a := a)
    (.perm (.symm (.assoc _ _ _)) (ha.copy true false false)) h)
  rintro ⟨i,j⟩
  by_cases he : i = j <;> simp [trip,he]

theorem Has.readDiagonal [Fintype A] [DecidableEq A] (ha : Alphabet k Γ a) {x : A → ℂ}
    (h : Has k Γ a (diagonal x)) : Draw k Γ a x := by
  apply Draw.without_change (Draw.applyRight (a := a) h ha.ones)
  intro i
  simp [diagonal_apply]

theorem Draw.pointwise [Fintype A] (ha : Alphabet k Γ a) {x y : A → ℂ}
    (h : Draw k Γ a x) (g : Draw k Γ a y) :
    Draw k Γ a (fun i => x i * y i) := by
  apply Draw.without_change (Draw.applyRight (a := a) (h.diagonal ha) g)
  intro i
  simp [Matrix.diagonal_apply]

end Holant

import Holant.Wires
import Mathlib.Data.Finsupp.Multiset

/-!
# Monomials on a tensor product of physical wire types

Two entries of positive tensor words give the same monomial precisely
when one simultaneous permutation of like slots takes the ordered pair
of indices to the other pair. Here is the constructive direction.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

structure Site where
  ι : Type
  name : ℕ
  [finite : Finite ι]
  [ne : Nonempty ι]

instance (s : Site) : Fintype s.ι := @Fintype.ofFinite _ s.finite
attribute [instance] Site.ne

structure Cell where
  site : Site
  row : site.ι
  col : site.ι

abbrev plus (s : Site) := Bundle.atom s.ι s.name true

variable {A B C I : Type}

def Plain : {A : Type} → Bundle A → Prop
  | _, .empty => True
  | _, @Bundle.atom _ _ s _ _ => s = true
  | _, .pair a b => Plain a ∧ Plain b

def bag : {A : Type} → Bundle A → A → A → Multiset Cell
  | _, .empty, _, _ => 0
  | _, @Bundle.atom I n _ _ _, i, j => {⟨⟨I,n⟩,i,j⟩}
  | _, .pair a b, i, j => bag a i.1 j.1 + bag b i.2 j.2

variable {a : Bundle A} {b : Bundle B} {c : Bundle C}

theorem perm_bag {e : A ≃ B} (h : a.Perm b e) (i j : A) :
    bag b (e i) (e j) = bag a i j := by
  induction h with
  | refl => rfl
  | comm => exact add_comm _ _
  | assoc => exact (add_assoc _ _ _).symm
  | unit => exact (add_zero _).symm
  | @symm _ _ _ _ e _ ih => simpa using (ih (e.symm i) (e.symm j)).symm
  | trans _ _ ih ig => exact (ig _ _).trans (ih _ _)
  | prod _ _ ih ig => exact congrArg₂ (· + ·) (ih _ _) (ig _ _)

theorem empty_of_zero (i j : A) (h : bag a i j = 0) :
    ∃ e : A ≃ Unit, a.Perm .empty e := by
  induction a with
  | empty => exact ⟨_,.refl _⟩
  | atom => simp [bag] at h
  | pair a b ha hb =>
    simp only [bag,add_eq_zero] at h
    obtain ⟨e,he⟩ := ha _ _ h.1
    obtain ⟨f,hf⟩ := hb _ _ h.2
    exact ⟨_,(he.prod hf).trans (.unit _)⟩

theorem take_cell (ha : Plain a) (i j : A) (z : Cell) (h : z ∈ bag a i j) :
    ∃ (B : Type) (b : Bundle B) (e : A ≃ z.site.ι × B),
      Plain b ∧ a.Perm (plus z.site ⊙ₕ b) e ∧ (e i).1 = z.row ∧ (e j).1 = z.col := by
  induction a with
  | empty => simp [bag] at h
  | @atom I n s _ _ =>
    have : s = true := ha
    subst s
    simp only [bag,Multiset.mem_singleton] at h
    subst z
    exact ⟨Unit,.empty,_,trivial,(Bundle.Perm.unit _).symm,rfl,rfl⟩
  | pair a b ia ib =>
    rcases Multiset.mem_add.mp h with h|h
    · obtain ⟨C,c,e,hc,he,hi,hj⟩ := ia ha.1 _ _ h
      exact ⟨_,c ⊙ₕ b,_,⟨hc,ha.2⟩,(he.prod (.refl b)).trans (.assoc _ _ _),hi,hj⟩
    · obtain ⟨C,c,e,hc,he,hi,hj⟩ := ib ha.2 _ _ h
      exact ⟨_,c ⊙ₕ a,_,⟨hc,ha.1⟩,((Bundle.Perm.comm _ _).trans
        (he.prod (.refl a))).trans (.assoc _ _ _),hi,hj⟩

theorem take_bag (ha : Plain a) (hb : Plain b) (i j : A) (r s : B) (t : Multiset Cell)
    (h : bag a i j = bag b r s + t) :
    ∃ (C : Type) (c : Bundle C) (e : A ≃ B × C),
      Plain c ∧ a.Perm (b ⊙ₕ c) e ∧ (e i).1 = r ∧ (e j).1 = s ∧
        bag c (e i).2 (e j).2 = t := by
  induction b generalizing A t with
  | empty =>
    exact ⟨_,a,_,ha,(Bundle.Perm.unit _).symm.trans (.comm _ _),rfl,rfl,by simpa [bag] using h⟩
  | @atom I n sg _ _ =>
    have : sg = true := hb
    subst sg
    obtain ⟨C,c,e,hc,he,hi,hj⟩ := take_cell ha i j ⟨⟨I,n⟩,r,s⟩ (by rw [h]; simp [bag])
    refine ⟨C,c,e,hc,he,hi,hj,?_⟩
    have hu := (perm_bag he i j).trans h
    simp only [bag,hi,hj] at hu
    exact add_left_cancel hu
  | pair b c ib ic =>
    rw [bag,add_assoc] at h
    obtain ⟨D,d,e,hd,he,hi,hj,ht⟩ := ib ha hb.1 i j _ _ _ h
    obtain ⟨E,u,f,hu,hf,hr,hs,hw⟩ := ic hd hb.2 _ _ _ _ _ ht
    exact ⟨E,u,_,hu,(he.trans ((Bundle.Perm.refl b).prod hf)).trans (.symm (.assoc _ _ _)),
      Prod.ext hi hr,Prod.ext hj hs,hw⟩

theorem matched_bag (ha : Plain a) (hb : Plain b) {i j : A} {r s : B}
    (h : bag a i j = bag b r s) : ∃ e : A ≃ B, a.Perm b e ∧ e i = r ∧ e j = s := by
  obtain ⟨C,c,e,_,he,hi,hj,hc⟩ := take_bag ha hb i j r s 0 (h.trans (add_zero _).symm)
  obtain ⟨f,hf⟩ := empty_of_zero _ _ hc
  exact ⟨_,(he.trans ((Bundle.Perm.refl b).prod hf)).trans (.unit _),hi,hj⟩

end Holant.Replica

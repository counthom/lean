import Holant.TypedPairs

/-!
# Comparing typed boundary lists on every input at once

A mark records the sign and the whole coordinate function of an atomic
wire. Equal multisets give one legal slot permutation, independent of the
choice of input, including in the presence of repeated types.
-/

noncomputable section
namespace Holant.Layout
open Replica

structure Mark (X : Type) where
  site : Site
  sign : Bool
  cell : X → site.ι

variable {X A B : Type}

def marks : {A : Type} → Bundle A → (X → A) → Multiset (Mark X)
  | _, .empty, _ => 0
  | _, @Bundle.atom I n s _ _, f => {⟨⟨I,n⟩,s,f⟩}
  | _, .pair a b, f => marks a (fun x => (f x).1) + marks b (fun x => (f x).2)

variable {a : Bundle A} {b : Bundle B}

theorem perm {e : A ≃ B} (h : a.Perm b e) (f : X → A) :
    marks b (fun x => e (f x)) = marks a f := by
  induction h with
  | refl => rfl
  | comm => exact add_comm _ _
  | assoc => exact (add_assoc _ _ _).symm
  | unit => exact (add_zero _).symm
  | @symm _ _ _ _ e _ ih => simpa using (ih (fun x => e.symm (f x))).symm
  | trans _ _ ih ig => exact (ig _).trans (ih _)
  | prod _ _ ih ig => exact congrArg₂ (· + ·) (ih _) (ig _)

theorem empty (f : X → A) (h : marks a f = 0) :
    ∃ e : A ≃ Unit, a.Perm .empty e := by
  induction a with
  | empty => exact ⟨_,.refl _⟩
  | atom => simp [marks] at h
  | pair a b ha hb =>
    simp only [marks,add_eq_zero] at h
    obtain ⟨e,he⟩ := ha _ h.1
    obtain ⟨g,hg⟩ := hb _ h.2
    exact ⟨_,(he.prod hg).trans (.unit _)⟩

theorem take (f : X → A) (z : Mark X) (h : z ∈ marks a f) :
    ∃ (B : Type) (b : Bundle B) (e : A ≃ z.site.ι × B),
      a.Perm (.atom z.site.ι z.site.name z.sign ⊙ₕ b) e ∧
        ∀ x, (e (f x)).1 = z.cell x := by
  induction a with
  | empty => simp [marks] at h
  | @atom I n s _ _ =>
    simp only [marks,Multiset.mem_singleton] at h
    subst z
    exact ⟨Unit,.empty,_,(Bundle.Perm.unit _).symm,fun _ => rfl⟩
  | pair a b ia ib =>
    rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨C,c,e,he,hi⟩ := ia _ h
      exact ⟨_,c ⊙ₕ b,_,(he.prod (.refl b)).trans (.assoc _ _ _),hi⟩
    · obtain ⟨C,c,e,he,hi⟩ := ib _ h
      exact ⟨_,c ⊙ₕ a,_,((Bundle.Perm.comm _ _).trans
        (he.prod (.refl a))).trans (.assoc _ _ _),hi⟩

theorem take_all (f : X → A) (g : X → B) (t : Multiset (Mark X))
    (h : marks a f = marks b g + t) :
    ∃ (C : Type) (c : Bundle C) (e : A ≃ B × C),
      a.Perm (b ⊙ₕ c) e ∧ (∀ x, (e (f x)).1 = g x) ∧
        marks c (fun x => (e (f x)).2) = t := by
  induction b generalizing A t with
  | empty =>
    exact ⟨_,a,_,(Bundle.Perm.unit _).symm.trans (.comm _ _),
      fun _ => rfl,by simpa [marks] using h⟩
  | @atom I n sg _ _ =>
    obtain ⟨C,c,e,he,hi⟩ := take (a := a) f ⟨⟨I,n⟩,sg,g⟩ (by rw [h]; simp [marks])
    refine ⟨C,c,e,he,hi,?_⟩
    have hu := (perm he f).trans h
    simp only [marks,hi] at hu
    exact add_left_cancel hu
  | pair b c ib ic =>
    rw [marks,add_assoc] at h
    obtain ⟨D,d,e,he,hi,ht⟩ := ib f _ _ h
    obtain ⟨E,u,r,hr,hj,hw⟩ := ic _ _ _ ht
    exact ⟨E,u,_,(he.trans ((Bundle.Perm.refl b).prod hr)).trans (.symm (.assoc _ _ _)),
      fun x => Prod.ext (hi x) (hj x),hw⟩

theorem match_marks {f : X → A} {g : X → B} (h : marks a f = marks b g) :
    ∃ e : A ≃ B, a.Perm b e ∧ ∀ x, e (f x) = g x := by
  obtain ⟨C,c,e,he,hi,hc⟩ := take_all f g 0 (h.trans (add_zero _).symm)
  obtain ⟨r,hr⟩ := empty _ hc
  exact ⟨_,(he.trans ((Bundle.Perm.refl b).prod hr)).trans (.unit _),hi⟩

end Holant.Layout

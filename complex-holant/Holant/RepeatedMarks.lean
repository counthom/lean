import Holant.GraphSynthesis

/-!
# Multiplicities of the atomic coordinates of a repeated bundle

Constant coordinates need separate attention. A bundle of dimension
greater than one can still have individual factors of dimension one.
The counts of their marks do not depend on a surjective
parametrization of the inputs.
-/

noncomputable section
namespace Holant.Layout
open Classical Measurement
variable {X A B D J : Type} {a : Bundle A} {b : Bundle D} {m : Mark X} {e : A ≃ (J → D)}

def Mark.Fixed (m : Mark X) := ∀ x y, m.cell x = m.cell y

theorem Mark.depends (f : X → A) (h : m ∈ marks a f) (x y : X) (u : f x = f y) :
    m.cell x = m.cell y := by
  induction a with
  | empty => simp [marks] at h
  | atom =>
    obtain rfl := Multiset.mem_singleton.mp h
    exact u
  | pair a b ha hb =>
    rcases Multiset.mem_add.mp h with l|l
    · exact ha _ l (congrArg Prod.fst u)
    exact hb _ l (congrArg Prod.snd u)

theorem Mark.Fixed.count (h : m.Fixed) (a : Bundle A) {f g : X → A}
    (u : Function.Surjective f) (v : Function.Surjective g) :
    (marks a f).count m = (marks a g).count m := by
  induction a with
  | empty => rfl
  | @atom I n s _ _ =>
    have r (w : X → I) (hw : Function.Surjective w)
        (b : m = ⟨⟨I,n⟩,s,w⟩) : Subsingleton I := by
      subst m
      refine ⟨fun i j => ?_⟩
      obtain ⟨x,rfl⟩ := hw i
      obtain ⟨y,rfl⟩ := hw j
      exact h x y
    simp only [marks,Multiset.count_singleton]
    split <;> split
    · rfl
    · have l := r f u (by assumption)
      exact (by have : f = g := funext (fun x => l.elim _ _); subst g; contradiction)
    · have l := r g v (by assumption)
      exact (by have : f = g := funext (fun x => l.elim _ _); subst g; contradiction)
    rfl
  | pair a b ha hb =>
    let := a.nonempty
    let := b.nonempty
    simp only [marks,Multiset.count_add]
    exact congrArg₂ (· + ·)
      (ha (Prod.fst_surjective.comp u) (Prod.fst_surjective.comp v))
      (hb (Prod.snd_surjective.comp u) (Prod.snd_surjective.comp v))

theorem repeated_counts (s : Repeated b a) :
    ∃ n : ℕ, Nat.card A = Nat.card D ^ n ∧
      ∀ {X : Type} (f : X → A) (g : X → D), Function.Surjective f → Function.Surjective g →
      (marks a f).card = n * (marks b g).card ∧
      ∀ m : Mark X, m.Fixed → (marks a f).count m = n * (marks b g).count m := by
  induction s with
  | empty => exact ⟨0,by simp,fun _ _ _ _ => by simp [marks]⟩
  | single =>
    have z {T R : Type} (w : Bundle R) (u v : T → R) :
        (marks w u).card = (marks w v).card := by
      induction w with
      | empty => rfl
      | atom => simp [marks]
      | pair a b h g => simp only [marks,Multiset.card_add]; exact congrArg₂ (· + ·) (h _ _) (g _ _)
    refine ⟨1,by simp,?_⟩
    intro X f g u v
    exact ⟨by simpa using z b f g,fun m h => by simpa using h.count b u v⟩
  | @pair A B a c _ _ l r =>
    obtain ⟨i,hi,t⟩ := l
    obtain ⟨j,hj,w⟩ := r
    let := a.nonempty
    let := c.nonempty
    refine ⟨i+j,by rw [Nat.card_prod,hi,hj,pow_add],?_⟩
    intro X f g u v
    obtain ⟨x,h⟩ := t _ _ (Prod.fst_surjective.comp u) v
    obtain ⟨y,k⟩ := w _ _ (Prod.snd_surjective.comp u) v
    refine ⟨?_,fun m e => ?_⟩
    · exact (Multiset.card_add _ _).trans ((congrArg₂ (· + ·) x y).trans (add_mul _ _ _).symm)
    exact (Multiset.count_add _ _ _).trans
      ((congrArg₂ (· + ·) (h m e) (k m e)).trans (add_mul _ _ _).symm)

end Holant.Layout

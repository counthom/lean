import Holant.IndexedMinimum

/-!
# Keeping the classical names fixed in a simultaneous specialization
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {A : Type} {a : Bundle A} {k : Subfield ℂ} {Γ Δ : Menu}
    {p : TagMap} {g : Change}

theorem InCone.enlarge {x : A → ℂ} (h : InCone k Γ a x) (e : Γ ⊆ Δ) :
    InCone k Δ a x := by
  apply InCone.of_drawings
  refine zClosure_mono ?_ h.drawings
  rintro _ (rfl|hy)
  · exact Or.inl rfl
  exact Or.inr (Draw.mono e hy)

theorem NamedAdjoints.append (h : NamedAdjoints k Γ) (r : NamedAdjoints k Δ) :
    NamedAdjoints k (Γ ++ Δ) := by
  intro t ht
  rcases List.mem_append.mp ht with ht|ht
  · exact (h t ht).enlarge (List.subset_append_left _ _)
  exact (r t ht).enlarge (List.subset_append_right _ _)

theorem Models.sublist (h : Models k Γ p Δ g) {Λ : Menu} (e : Λ ⊆ Δ) :
    Models k Γ p Λ g := by
  refine ⟨fun _ ht => h.named _ (e ht),?_⟩
  rintro _ _ _ _ n b ⟨t,ht,u⟩
  exact h.wire n b ⟨t,e ht,u⟩

theorem Models.append {Λ : Menu} (h : Models k Γ p Δ g) (r : Models k Γ p Λ g) :
    Models k Γ p (Δ ++ Λ) g := by
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact h.named _ ht
    exact r.named _ ht
  rintro _ _ _ _ n b ⟨t,ht,u⟩
  rcases List.mem_append.mp ht with ht|ht
  · exact h.wire n b ⟨t,ht,u⟩
  exact r.wire n b ⟨t,ht,u⟩

variable {U : Type*} {I : Type} {c : U → I → ℂ} {F : U → Menu} {S : Set U} {x : U}

/-- Every name has a polynomial continuation through the parameter
space. No condition is imposed on the order or number of repetitions. -/
def Parametric (c : U → I → ℂ) (F : U → Menu) :=
  ∀ x, ∀ t ∈ F x, ∃ f : U → t.ι → ℂ, f x = t.val ∧
    (∀ i, PolyFn c (fun y => f y i)) ∧ ∀ y, tab t.slots (f y) ∈ F y

theorem Parametric.append (h : Parametric c F) (Δ : Menu) :
    Parametric c (fun x => F x ++ Δ) := by
  intro x t ht
  rcases List.mem_append.mp ht with ht|ht
  · obtain ⟨f,e,m,v⟩ := h x t ht
    exact ⟨f,e,m,fun y => List.mem_append_left _ (v y)⟩
  exact ⟨fun _ => t.val,rfl,fun _ => PolyFn.const _ _,fun _ => List.mem_append_right _ ht⟩

theorem Parametric.limit {T : Change → Prop} (h : Parametric c F) (hx : x ∈ zClosure c S)
    (b : ∀ y ∈ S, ∃ g, Models k Γ p (F y) g ∧ T g) :
    TagLimit k Γ p (F x) (initial (F x)) T := by
  choose f e m u using (fun i : Fin (F x).length => h x ((F x).get i) (List.get_mem _ _))
  let v (y : U) : Values (F x) := fun i => f i y
  have he : initial (F x) = v x := (funext e).symm
  rw [he]
  refine zClosure_map (F := v) (fun i => m i.1 i.2) hx ?_
  intro y hy
  obtain ⟨g,hg,r⟩ := b y hy
  apply mem_zClosure
  refine ⟨g,hg.sublist ?_,r⟩
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact u i y

theorem TagMap.live {B : Type} [Finite B] [Nonempty B] {n : ℕ}
    (h : Live Γ (p.lower a)) (r : a.uses B n) (b : Bool) :
    Live Γ (p.lower (Bundle.atom B n b)) := by
  induction a with
  | empty => exact False.elim r
  | atom I m s =>
    obtain ⟨rfl,rfl⟩ := r
    cases s <;> cases b
    · exact h
    · simpa only [TagMap.lower,Bundle.side_f,Bundle.side_t,Bundle.dual_dual] using h.dual
    · exact h.dual
    exact h
  | pair a c ia ic =>
    rcases r with r|r
    · exact ia h.left r
    exact ic h.right r

theorem Models.of_names (h : ∀ t ∈ Δ,
    Live Γ (p.lower t.slots) ∧ InCone k Γ (p.lower t.slots) (g.run t.slots t.val)) :
    Models k Γ p Δ g := by
  refine ⟨fun _ ht => (h _ ht).2,?_⟩
  rintro I i _ d n b ⟨t,ht,u⟩
  obtain rfl : d = Classical.typeDecidableEq I := Subsingleton.elim _ _
  exact coneMap_of_has (TagMap.live (h t ht).1 u b).wires

end Holant.Replica

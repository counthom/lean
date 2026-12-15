import Holant.ParamMenus

/-!
# Fixed classical labels in a numerical system

Each pin and each orientation of the ternary equality is included.
These names can be appended after the replica argument.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout
open Classical Replica

variable {Z : Type} [Fintype Z] {z : Bundle Z} {k : Subfield ℂ}
    {Γ Δ : Menu} {p : TagMap} {g : Change}

def pins (z : Bundle Z) := listed (fun i : Bool × Z => tab (z.side i.1) (delta i.2))
def triples (z : Bundle Z) :=
  listed fun b : Bool × Bool × Bool => tab (z.side b.1 ⊙ₕ z.side b.2.1 ⊙ₕ z.side b.2.2) trip
def fixedLabels (z : Bundle Z) := pins z ++ triples z

theorem pin_mem (z : Bundle Z) (s : Bool) (i : Z) : tab (z.side s) (delta i) ∈ fixedLabels z :=
  List.mem_append_left _ (mem_listed.mpr ⟨(s,i),rfl⟩)

theorem triple_mem (z : Bundle Z) (r s t : Bool) :
    tab (z.side r ⊙ₕ z.side s ⊙ₕ z.side t) trip ∈ fixedLabels z :=
  List.mem_append_right _ (mem_listed.mpr ⟨(r,s,t),rfl⟩)

theorem fixed_alphabet (e : fixedLabels z ⊆ Δ) : Alphabet k Δ z :=
  ⟨fun s i => .named (e (pin_mem _ s i)),fun r s t => .named (e (triple_mem _ r s t))⟩

omit [Fintype Z] in
theorem side_flip (z : Bundle Z) (s : Bool) : (z.side s).dual = z.side (!s) := by
  cases s <;> simp

theorem fixed_adjoints (z : Bundle Z) (k : Subfield ℂ) : NamedAdjoints k (fixedLabels z) := by
  intro u hu
  rcases List.mem_append.mp hu with hu|hu
  · obtain ⟨⟨s,i⟩,rfl⟩ := mem_listed.mp hu
    change InCone _ _ (z.side s).dual (fun j => star (delta i j))
    rw [side_flip]
    exact (actual (.named (pin_mem z (!s) i))).same (by intro j; simp [delta])
  obtain ⟨⟨r,s,t⟩,rfl⟩ := mem_listed.mp hu
  change InCone _ _ (z.side r ⊙ₕ z.side s ⊙ₕ z.side t).dual (fun j => star (trip j))
  simp only [Bundle.dual_pair,side_flip]
  exact (actual (.named (triple_mem z (!r) (!s) (!t)))).same (by intro j; simp [trip])

variable [DecidableEq Z]

omit [DecidableEq Z] [Fintype Z] in
theorem lower_side (p : TagMap) (z : Bundle Z) (s : Bool) :
    p.lower (z.side s) = (p.lower z).side s := by cases s <;> simp

theorem fixed_side (h : g.matrix z = 1) (s : Bool) : g.matrix (z.side s) = 1 := by
  cases s
  · have e := g.dual z
    rwa [h,transpose_one,Matrix.one_mul] at e
  exact h

theorem fixed_model (l : Alphabet k Γ (p.lower z)) (e : g.matrix z = 1) :
    Models k Γ p (fixedLabels z) g := by
  apply Models.of_names
  intro u hu
  rcases List.mem_append.mp hu with hu|hu
  · obtain ⟨⟨s,i⟩,rfl⟩ := mem_listed.mp hu
    change Live _ (p.lower (z.side s)) ∧ InCone _ _ _ (g.run (z.side s) (delta i))
    simp only [tab,lower_side,g.run_eq,fixed_side e,one_mulVec]
    exact ⟨live_draw (l.pin s i),actual (l.pin s i)⟩
  obtain ⟨⟨r,s,t⟩,rfl⟩ := mem_listed.mp hu
  simp only [tab,TagMap.pair,lower_side,g.run_eq,Change.matrix,fixed_side e,
    one_kronecker_one,one_mulVec]
  exact ⟨live_draw (l.copy r s t),actual (l.copy r s t)⟩

end Holant.Layout

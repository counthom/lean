import Holant.PathMoves

/-!
# Matrix factors and a split at one position

The size is the dimension of the defining representation, so products
of sizes equal the size of the algebra before the split.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual Measurement

variable {P A D J : Type} [Fintype P] [DecidableEq P] [Nonempty P]

abbrev Actions (P : Type) := Sq P → Prop

def degree (H : Actions P) := Nat.sqrt (Module.finrank ℂ (Submodule.span ℂ {X | H X}))
def scalars : Actions P := fun X => ∃ c : ℂ, X = c • (1 : Sq P)
def whole : Actions P := fun _ => True

def Simple (H : Actions P) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nonempty E)
    (T : TraceEmbedding E P), Realizes T H

structure Split [Fintype J] (H : Actions P) (B : J → Actions P) : Prop where
  simple : ∀ i, Simple (B i)
  sub : ∀ i X, B i X → H X
  commute : ∀ i j, i ≠ j → ∀ X Y, B i X → B j Y → X * Y = Y * X
  size : (∏ i, degree (B i)) = degree H

variable {H : Actions P}

omit [Nonempty P] in
theorem degree_eq [Fintype D] [DecidableEq D] {T : TraceEmbedding D P}
    (h : Realizes T H) : degree H = Fintype.card D := by
  rw [degree,Builds.span_image T h.image,pow_two,Nat.sqrt_eq]

omit [Nonempty P] in
theorem Simple.positive (h : Simple H) : 0 < degree H := by
  obtain ⟨E,e,d,n,T,h⟩ := h
  rw [degree_eq h]
  exact Fintype.card_pos

omit [Nonempty P] in
theorem Simple.scalar (h : Simple H) (z : ℂ) : H (z • (1 : Sq P)) := by
  obtain ⟨E,e,d,n,T,h⟩ := h
  exact (h.image _).mpr ⟨z • 1,by rw [map_smul,h.unital]⟩

omit [Nonempty P] in
theorem Simple.closed (h : Simple H) {X : Sq P} (hx : H X) : H Xᴴ := by
  obtain ⟨E,e,d,n,T,h⟩ := h
  exact h.star hx

omit [DecidableEq P] [Nonempty P] in
theorem degree_whole : degree (whole (P := P)) = Fintype.card P := by
  have hh : {X | (whole (P := P)) X} = Set.univ := rfl
  rw [degree,hh,Submodule.span_univ,finrank_top,Module.finrank_matrix,Module.finrank_self,
    mul_one,Nat.sqrt_eq]

theorem simple_whole : Simple (whole (P := P)) := by
  let T : TraceEmbedding P P := ⟨LinearMap.id,fun _ _ => rfl,1,by decide,by simp⟩
  exact ⟨P,inferInstance,inferInstance,inferInstance,T,rfl,fun _ => rfl,
    fun X => ⟨fun _ => ⟨X,rfl⟩,fun _ => trivial⟩⟩

theorem simple_scalars : Simple (scalars (P := P)) := by
  let T : TraceEmbedding Unit P :=
    { repr :=
        { toFun := fun X => X () () • (1 : Sq P)
          map_add' := fun X Y => by rw [Matrix.add_apply,add_smul]
          map_smul' := fun z X => by rw [Matrix.smul_apply,smul_eq_mul,smul_smul]; rfl }
      mul := fun X Y => by simp [mul_apply,smul_smul,mul_comm]
      copies := Fintype.card P
      positive := Fintype.card_pos
      trace := fun X => by simp [mul_comm,Matrix.trace] }
  refine ⟨Unit,inferInstance,inferInstance,inferInstance,T,?_,?_,?_⟩
  · simp [T]
  · intro X
    simp [T]
  · intro X
    exact ⟨fun ⟨c,h⟩ => ⟨of (fun _ _ => c),h.symm⟩,fun ⟨Y,h⟩ => ⟨Y () (),h.symm⟩⟩

theorem degree_scalars : degree (scalars (P := P)) = 1 := by
  have hh : {X | (scalars (P := P)) X} = (Submodule.span ℂ {(1 : Sq P)} : Set (Sq P)) := by
    ext X
    exact (exists_congr fun _ => eq_comm).trans Submodule.mem_span_singleton.symm
  rw [degree,hh,Submodule.span_eq,finrank_span_singleton (by exact one_ne_zero)]
  rfl

end Holant.Layout.Path

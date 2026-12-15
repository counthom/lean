import Holant.ActualClosure
import Holant.CoordinateCut

/-!
# Any rational classical cone point may be named

Take a prime piece of actual functions. Its generic support is constant,
so the diagonal version of the fixed support lemma applies immediately.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical Words

variable {A : Type} [Fintype A] {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {x : A → ℂ}

theorem generic_support {T : Set (A → ℂ)} (ht : PrimeSet id T) :
    ∃ B : A → Prop, zClosure id T ⊆
      zClosure id {y ∈ T | ∀ i, y i ≠ 0 ↔ B i} := by
  let B (i : A) := ∃ y ∈ T, y i ≠ 0
  obtain ⟨v,hv,he⟩ := ht.all_nonzero (J := Subtype B) (f := fun i y => y i)
    (fun i => PolyFn.var id i.val) (fun i => i.property)
  let f (y : A → ℂ) := ∏ i : Subtype B, y i
  have hp : PolyFn id f := PolyFn.prod (v := fun (y : A → ℂ) (i : Subtype B) => y i)
    fun i => PolyFn.var id i.val
  refine ⟨B,(ht.dense hp ⟨v,hv,Finset.prod_ne_zero_iff.mpr (fun i _ => he i)⟩).trans
    (zClosure_mono ?_)⟩
  rintro y ⟨hy,hne⟩
  refine ⟨hy,fun i => ⟨fun hi => ⟨y,hy,hi⟩,fun hi => ?_⟩⟩
  exact Finset.prod_ne_zero_iff.mp hne (⟨i,hi⟩ : Subtype B) (Finset.mem_univ _)

theorem InCone.classical (h : InCone k Γ a x) (ha : Alphabet k Γ a)
    (ho : ∀ i, x i ∈ k) : Adjoin k Γ a x := by
  by_cases hn : x = 0
  · have hh := Draw.scale _ k.zero_mem ha.ones
    rw [hn]
    exact (show Draw k Γ a (fun _ => 0) from by simpa using hh).adjoin
  obtain ⟨T,ht,hx,hp⟩ := prime_piece (h.nonzero hn)
  obtain ⟨B,hb⟩ := generic_support hp
  let S : Set (Sq A) := diagonal '' {y ∈ T | ∀ i, y i ≠ 0 ↔ B i}
  have hs : diagonal x ∈ Words.cone S := by
    refine zClosure_map (F := diagonal) (c := id) (d := entries) ?_ (hb hx)
      (fun y hy => Words.actual (Set.mem_image_of_mem _ hy))
    rintro ⟨i,j⟩
    by_cases he : i = j
    · subst j
      simp only [entries,diagonal_apply_eq]
      exact PolyFn.var id i
    simp only [entries,diagonal_apply_ne _ he]
    exact PolyFn.const _ _
  have hd : Admits k Γ a a (diagonal x) := by
    refine Words.fixed (Cut.retract B) ?_ hs ?_
    · rintro _ ⟨y,⟨hy,he⟩,rfl⟩
      exact ⟨Draw.diagonal ha (ht hy),Cut.diag_off B (fun i => (he i).mp),
        Cut.diag_unit B (fun i => (he i).mpr)⟩
    intro i j
    rw [diagonal_apply]
    split <;> simp [ho]
  intro Δ e
  obtain ⟨Ω,f,hf⟩ := hd e
  exact ⟨Ω,f,Has.readDiagonal (ha.keep (e.trans f)) hf⟩

end Holant.Replica

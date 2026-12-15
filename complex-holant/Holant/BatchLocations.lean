import Holant.BatchLines

/-!
# The local degree controls the batch bound

Count the ends of each sign and sector at a vertex by injecting
them into its slots. Use one old vertex as the name of each batch.
Any unused vertex index represents an empty product of value one.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression.Fusion
open Classical Replica Residual Network Tower Measurement Measurement.Closing Measurement.Device

variable {M U X T Y : Type} [Fintype M] [Fintype U] [Fintype X]
    {p : Port} {q : U → Port} {G : X → Ports (M ⊕ U)}
    {k : Subfield ℂ} {Γ : Menu} {ps : List Port}
variable [DecidableEq X] {m B : ℕ} {I : Type} [DecidableEq I]
open Finset

abbrev endpointOf (c : Closed G) (s : Bool) (i : M) := owner c (.inl i,s)

omit [Fintype M] [Fintype U] [Fintype X] [DecidableEq X] in
theorem owner_slot (c : Closed G) {z : (M ⊕ U) × Bool} {x : X} (h : owner c z = x) :
    ∃ j : (G x).I, atEdge G ⟨x,j⟩ = z := by
  obtain ⟨⟨y,j⟩,rfl⟩ := c.surjective z
  rw [owner_at] at h
  subst x
  exact ⟨j,rfl⟩

omit [Fintype U] [Fintype X] in
theorem count_bound (c : Closed G) (t : M → I) (s : Bool) (x : X) (j : I) :
    0 ≤ Batch.number t (endpointOf c s) x j ∧
      Batch.number t (endpointOf c s) x j ≤ (Fintype.card (G x).I : ℤ) := by
  let S := univ.filter (fun i => endpointOf c s i ∈ ({x} : Finset X) ∧ t i = j)
  have f (i : S) : ∃ r : (G x).I, atEdge G ⟨x,r⟩ = (.inl i.val,s) :=
    owner_slot c (mem_singleton.mp (mem_filter.mp i.property).2.1)
  choose r h using f
  have g : Function.Injective r := by
    intro i l e
    have u := h i
    rw [e,h l] at u
    exact Subtype.ext (Sum.inl.inj (Prod.mk.inj u.symm).1)
  have b := Fintype.card_le_of_injective r g
  rw [Fintype.card_coe] at b
  have e := Batch.sum_number t (endpointOf c s) {x} j
  rw [sum_singleton] at e
  change Batch.number _ _ _ _ = (S.card : ℤ) at e
  omega

def Degree (G : X → Ports (M ⊕ U)) (m : ℕ) := ∀ x, Fintype.card (G x).I ≤ m

omit [Fintype U] [Fintype X] in
theorem profile_bound (c : Closed G) (t : M → I) (d : Degree G m) (x : X) (j : I) :
    |Batch.profile t (endpointOf c false) (endpointOf c true) x j| ≤ (m : ℤ) := by
  have := d x
  have a := count_bound c t false x j
  have b := count_bound c t true x j
  rw [Batch.profile,abs_le]
  omega

def Small (a : X → X) (B : ℕ) := ∀ y, Fintype.card {i // a i = y} ≤ B

theorem representatives [Nonempty X] (f : X → Finset X)
    (b : ∀ y, (univ.filter (fun x => f x = f y)).card ≤ B) :
    ∃ a : X → X, Small a B ∧ ∀ i j, f i = f j → a i = a j := by
  let a := fun x => Function.invFun f (f x)
  have e (x : X) : f (a x) = f x := Function.invFun_eq ⟨x,rfl⟩
  refine ⟨a,fun y => ?_,fun i j h => congrArg (Function.invFun f) h⟩
  rw [Fintype.card_subtype]
  apply le_trans _ (b y)
  apply card_le_card
  intro i hi
  obtain ⟨u,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨u,(e i).symm.trans (congrArg f h)⟩

omit [Fintype U] [Fintype M] in
theorem Degree.collect (d : Degree G m) {a : X → X} (u : Small a B) :
    Degree (collectPorts G a) (B * m) := by
  intro y
  change Fintype.card (Σ i : {i // a i = y}, (G i.val).I) ≤ _
  rw [Fintype.card_sigma]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => d i.val)).trans
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using Nat.mul_le_mul_right m (u y)

end Holant.Layout.Compression.Fusion

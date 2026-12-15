import Holant.MeasurementOriented

/-!
# Both measurements from a physical family of paired letters

This is the single-sector form. The initial paired alphabet may have
unused labels and arbitrary multiplicities. Both final alphabets are
exact and remain available simultaneously.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {I J G D : Type} [Fintype I] [DecidableEq I] [Group G] [Fintype G]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype J] [DecidableEq J]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {b : Bundle D}
  {F : I → Sq (D × D)} {N : ℕ} {v : J → J ⊕ J → ℤ}

def BothMeasurements {G : Type} [CommGroup G] [Fintype G]
    (k : Subfield ℂ) (Γ : Menu) (b : Bundle D) (v : J → J ⊕ J → ℤ)
    (U : G → RayMatrix D) : Prop :=
    ∃ (Q : RaySystem G D) (A : Type) (_ : Fintype A) (_ : DecidableEq A)
      (u : Bundle A) (e : A ≃ (J → D)) (Δ : Menu) (n m : ℕ),
      Q.U = U ∧ Sites b u e ∧ Extends k Γ Δ ∧
      Labels k Δ n (ends b) Q.mixedGate ∧ Resolution Q.mixedGate ∧
      Labels k Δ m (u ⊙ₕ u) (fun s => (Q.measurement v s).submatrix (doubles e) (doubles e)) ∧
      Resolution (fun s => (Q.measurement v s).submatrix (doubles e) (doubles e))

/-- Any code with the specified common exponent may be used. -/
theorem RaySystem.both (P : RaySystem G D)
    (h : Exposed k Γ a (b ⊙ₕ b) F) (hc : Copies k Γ a)
    (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (hr : Set.range F \ {0} = Set.range (fun g => gateOf (P.U g)))
    (hn : Fintype.card G ∣ N) (hv : IntegerRows (2 * N) v) :
    ∃ (_ : CommGroup G), BothMeasurements (G := G) k Γ b v P.U := by
  classical
  have ha (i : I) : F i = 0 ∨ ∃ g, F i = gateOf (P.U g) := by
    by_cases hz : F i = 0
    · exact Or.inl hz
    · have he : F i ∈ Set.range F \ {0} := ⟨⟨i, rfl⟩, hz⟩
      rw [hr] at he
      obtain ⟨g, hg⟩ := he
      exact Or.inr ⟨g, hg.symm⟩
  have ht (g : G) : ∃ i, F i = gateOf (P.U g) := by
    have he : gateOf (P.U g) ∈ Set.range (fun g => gateOf (P.U g)) := ⟨g, rfl⟩
    rw [← hr] at he
    exact he.1
  let cg : CommGroup G := { ‹Group G› with mul_comm := P.abelian h hc hq hk ht }
  let Q : RaySystem G D := P
  obtain ⟨Λ, n, f, hu⟩ := Q.mixed_labels h hc ha ht
  obtain ⟨A, u, e, hs⟩ := Sites.exists_sites b J
  let : Finite A := u.finite
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨Δ, m, g, hw⟩ := Q.oriented_labels (Q.paired_of_labels hu) (Copies.atom hu) hs hn hv
  refine ⟨cg, Q, A, inferInstance, inferInstance, u, e, Δ, n, m, rfl, hs, f.trans g, ?_,
    Q.mixed_resolution, hw, (Q.measurement_resolution hn hv).submatrix _⟩
  exact ⟨g.over, fun s => g.keep (hu.read s), fun s i => g.keep (hu.fix s i),
    fun s => g.keep (hu.triple s)⟩

end
end Holant.Measurement

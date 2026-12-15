import Holant.MeasurementImplementers

/-!
# The two-copy factor

For each central block take an orthonormal family spanning its image.
The nonzero images jointly span all matrices. The stated classical word
tests apply to the two orientations of the exposed Kraus matrices. They
force every image to be a line and recover the full projective group of
paired unitaries directly on the displayed tensors.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {D J : Type} [Fintype D] [DecidableEq D] [Nonempty D]

def twoGate {I : Type} [Fintype I] (K : I → Sq D) : Sq (D × D) :=
  (Fintype.card D : ℂ) • (∑ i, K i ⊗ₖ (K i)ᴴ)

theorem two_copy_rays {I : J → Type} [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    {K : ∀ j, I j → Sq D} {F S : Set (Super D D)} (h : WordTests F S)
    (hk : ∀ j, HSOrthonormal (K j))
    (hs : Submodule.span ℂ (Set.range fun p : (j : J) × I j => K p.1 p.2) = ⊤)
    (h₁ : ∀ j, (Fintype.card D : ℂ) • Holant.kraus (K j) ∈ F)
    (h₂ : ∀ j, (Fintype.card D : ℂ) • (Holant.kraus (K j))ᴴ ∈ F) :
    (∀ j, ∃ i : I j, ∀ b, b = i) ∧
    ∃ (_ : Fintype (implementingGroup F)) (P : RaySystem (implementingGroup F) D),
      (∀ g, ((P.U g)⁻¹).val = (P.U g).valᴴ) ∧
      Set.range (fun j => twoGate (K j)) = Set.range (fun g => gateOf (P.U g)) := by
  choose U hu hi he hf hg using fun j => h.hs_exposed (hk j) (h₁ j) (h₂ j)
  refine ⟨?_, ?_⟩
  · intro j
    obtain ⟨i, hsingle, _⟩ := hi j
    exact ⟨i, hsingle⟩
  have hm (j : J) : U j ∈ implementers F :=
    ⟨hu j, Submonoid.subset_closure ((hf j) ▸ h₁ j),
      Submonoid.subset_closure ((hg j) ▸ h₂ j)⟩
  have hspan : Submodule.span ℂ (Set.range fun j => (U j).val) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, b⟩, rfl⟩
    obtain ⟨i, hsingle, heq⟩ := hi j
    have hc : (Real.sqrt (Fintype.card D) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
        (by exact_mod_cast Fintype.card_pos))
    have hb : (Real.sqrt (Fintype.card D) : ℂ) • K j b ∈
        Submodule.span ℂ (Set.range fun j => (U j).val) :=
      Submodule.subset_span ⟨j, by rw [hsingle b]; exact heq⟩
    change K j b ∈ Submodule.span ℂ (Set.range fun j => (U j).val)
    simpa only [inv_smul_smul₀ hc] using
      Submodule.smul_mem _ (Real.sqrt (Fintype.card D) : ℂ)⁻¹ hb
  obtain ⟨inst, P, hp, hall⟩ := projected_system
    (fun V hv hn => h.implementer_trace hv hn) hm hspan
  refine ⟨inst, P, fun g => (hp g).2.1, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨j, rfl⟩
    let g : implementingGroup F := ⟨ray (U j), U j, hm j, rfl⟩
    exact ⟨g, (paired_ray (show ray (P.U g) = ray (U j) from (hp g).1)).trans (he j).symm⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨j, hj⟩ := hall g
    exact ⟨j, (he j).trans (paired_ray (hj.trans (hp g).1.symm))⟩

end
end Holant.Measurement

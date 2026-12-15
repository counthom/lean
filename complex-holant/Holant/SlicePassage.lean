import Holant.ConePassage

/-!
# Transport of a joint cone point with its classical argument fixed

After pulling the alphabet back to its original coordinates, every
slice transforms by the same physical change. The new family is
assembled before choosing any labels.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ Δ : Menu} {k : Subfield ℂ} {A B I : Type} {a : Bundle A} {b : Bundle B}
    {x y z u : A → ℂ} {v : Values Γ}

variable [Fintype I] [DecidableEq I] {i j : Bundle I} {F : I → A → ℂ}

theorem Pull.slices (r : Pull k Γ v i Δ j) (hv : inOrbitClosure Γ v)
    (h : Slices k Γ i a F) :
    ∃ G, Slices k Δ j a G ∧ ∀ l, CarriesTensor Γ v a (F l) (G l) := by
  let := @Fintype.ofFinite _ a.finite
  obtain ⟨T,ht,t,e⟩ := r.basis
  obtain ⟨_,⟨H,hH,rfl,he⟩,d⟩ := InCone.transport h hv r.keep
  let M : Matrix I A ℂ := Matrix.of F
  let N (w : Values Γ) : Matrix I A ℂ := of fun l p => H w (l,p)
  have hn : PolyMatrix (coords Γ) N := fun l p => hH (l,p)
  let G (w : Values Γ) (l : I) (p : A) := (T w * N w) l p
  refine ⟨G v,?_,fun l => ⟨fun w => G w l,fun p => ht.mul hn l p,rfl,fun g => ?_⟩⟩
  · have u := InCone.join (a := j) (i := i) (b := a) (v := fun p => T v p.1 p.2) (w := H v) (actual t) d
    exact u.same (fun _ => rfl)
  have hm : N (moved Γ g) = g.matrix i * M * (g.matrix a)ᵀ := by
    ext b p
    exact congrFun ((he g).trans (g.mat _ _ M)) (b,p)
  have hc : T (moved Γ g) * N (moved Γ g) = M * (g.matrix a)ᵀ := by
    rw [hm,← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.one_mul]
  funext p
  change (T (moved Γ g) * N (moved Γ g)) l p = _
  rw [hc,Change.run_eq]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Holant.Replica

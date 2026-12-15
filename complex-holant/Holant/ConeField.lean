import Holant.ConeOps
import Holant.StarSpecialize
import Holant.RationalClosure

/-!
# Descending a positive definite obstruction from a diagram cone

Only the specialization of a failed minor needs to remain nonzero.
A Gram factor and its inverse witness positive definiteness by equations.
-/

open Matrix MvPolynomial
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {b : Bundle B}
  {z : I → ℂ} {s : Specialization k z}

theorem Specialization.Rel.sub {r t u v : ℂ} (h : s.Rel r u) (g : s.Rel t v) :
    s.Rel (r-t) (u-v) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    h.add ((s.constant (k.neg_mem k.one_mem)).mul g)

namespace Replica

theorem rays_dense (hg : Γ.over k) (a : Bundle A) :
    RationallyDense k id (Rays {x | Draw k Γ a x}) := by
  intro p hp x hx
  rcases hx with rfl|⟨y,hy,t,rfl⟩
  · exact hp _ (Or.inl rfl) (fun _ => k.zero_mem)
  let r := line y (MvPolynomial.map (algebraMap k ℂ) p)
  have he (c : ℂ) : Polynomial.eval c r = aeval (c • y) p := by
    unfold r
    rw [line_eval,MvPolynomial.eval_map,aeval_def]
  have h₀ : r = 0 := Words.poly_nat fun n => by
    rw [he]
    exact hp _ (Or.inr ⟨y,hy,n,rfl⟩)
      (fun i => k.mul_mem (natCast_mem k n) (Draw.over hy hg i))
  exact (he t).symm.trans (by rw [h₀,Polynomial.eval_zero])

theorem InCone.specialize {x y : A → ℂ} (h : InCone k Γ a x)
    (hg : Γ.over k) (hr : ∀ i, s.Rel (x i) (y i)) :
    InCone k Γ a y := (rays_dense hg a).specialize h hr

theorem ConeMap.specialize {M N : Matrix A B ℂ} (h : ConeMap k Γ a b M)
    (hg : Γ.over k) (hr : s.Mat M N) :
    ConeMap k Γ a b N := InCone.specialize h hg (fun i => hr i.1 i.2)

end Replica

variable [IsAlgClosed k] [ConjField k]

theorem specialize_pd [Fintype A] (k : Subfield ℂ) [IsAlgClosed k] [ConjField k]
    {H : Sq A} (h : H.PosDef) (c : ℂ) :
    ∃ (I : Type) (z : I → ℂ) (s : Specialization k z) (G : Sq A) (d : ℂ),
      s.Mat H G ∧ G.PosDef ∧ s.Rel c d := by
  let F := CFC.sqrt H
  have hf : F.PosDef := pd_sqrt h
  have he : Fᴴ * F = H := by rw [hf.isHermitian.eq]; exact pd_sqrt_mul_self h
  let x : (A × A) ⊕ (A × A) ⊕ Unit → ℂ := Sum.elim (flat F)
    (Sum.elim (flat F⁻¹) (fun _ => c))
  obtain ⟨I,z,s,hs⟩ := star_specialize k x
  choose v hv hw using hs
  let T : Sq A := Matrix.of fun i j => v (.inl (i,j))
  let U : Sq A := Matrix.of fun i j => v (.inr (.inl (i,j)))
  have ht : s.Mat F T := fun i j => hv (.inl (i,j))
  have ht' : s.Mat Fᴴ Tᴴ := fun i j => hw (.inl (j,i))
  have hu : s.Mat F⁻¹ U := fun i j => hv (.inr (.inl (i,j)))
  have hg := ht.mul hu
  rw [pd_mul_inv hf] at hg
  have hi : IsUnit T := (isUnit_iff_isUnit_det _).mpr
    (isUnit_det_of_right_inverse (hg.preserve Over.one))
  have hh := ht'.mul ht
  rw [he] at hh
  refine ⟨I,z,s,_,_,hh,?_,hv (.inr (.inr ()))⟩
  simpa using (PosDef.one (n := A) (R := ℂ)).conjTranspose_mul_mul_same
    (B := T) (mulVec_injective_of_isUnit hi)

open Replica

theorem NoQ.cone_pd (hq : NoQ k Γ) (hg : Γ.over k)
    {H : Sq (A × B)} (h : ConeMap k Γ (a ⊙ₕ b) (a ⊙ₕ b) H)
    (hp : H.PosDef) : Factors (A := A) (B := B) (R := ℂ) H := by
  have := a.finite
  have := b.finite
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  apply (factors_iff_minorLaw _).mpr
  intro i l j t p r q u
  by_contra hn
  obtain ⟨I,z,s,G,d,hr,hg',hc⟩ := specialize_pd k hp
    ((H (i,l) (j,t) * H (p,r) (q,u) - H (i,r) (j,u) * H (p,l) (q,t))⁻¹)
  have hd := ((hr (i,l) (j,t)).mul (hr (p,r) (q,u))).sub
    ((hr (i,r) (j,u)).mul (hr (p,l) (q,t)))
  have he := hd.nonzero hc (sub_ne_zero.mpr hn)
  obtain ⟨Δ,e,hd'⟩ := ((h.specialize hg hr).admits hg'.isUnit hr.over).realize hg
  have hf := hq e.reach a b G hd' hg'
  exact he (sub_eq_zero.mpr ((factors_iff_minorLaw _).mp hf i l j t p r q u))

end Holant

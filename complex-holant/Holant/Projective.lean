import Holant.HomogeneousLift
import Holant.PolynomialMaps

/-!
# Affine cones of projective closures

Include zero even on a boundary with no available drawing. Membership is
equivalent to a linear-span test in each strictly positive degree.
-/

open MvPolynomial
noncomputable section
namespace Holant.Replica
open Classical

variable {A B : Type} {S : Set (A → ℂ)} {T : Set (B → ℂ)} {x : A → ℂ} {m : ℕ}

theorem pure_smul (m : ℕ) (z : ℂ) (x : A → ℂ) :
    purePower m (z • x) = z^m • purePower m x := by
  funext i
  simp [purePower,Finset.prod_mul_distrib]

theorem pure_zero (A : Type) (hm : 0 < m) : purePower m (0 : A → ℂ) = 0 := by
  funext i
  simpa [zero_smul,zero_pow hm.ne'] using congrFun (pure_smul m 0 (0 : A → ℂ)) i

theorem Cone.zero (S : Set (A → ℂ)) : 0 ∈ Cone S := mem_zClosure (Or.inl rfl)

theorem Cone.actual (h : x ∈ S) : x ∈ Cone S :=
  mem_zClosure (Or.inr ⟨_,h,1,(one_smul ℂ x).symm⟩)

theorem Cone.scale (h : x ∈ Cone S) (z : ℂ) : z • x ∈ Cone S := by
  apply zClosure_map (F := fun x => z • x) (c := id) (d := id)
    (fun i => (PolyFn.const _ z).mul (PolyFn.var id i)) h
  rintro _ (rfl|⟨y,hy,c,rfl⟩)
  · simpa only [smul_zero] using! Cone.zero S
  · exact mem_zClosure (Or.inr ⟨y,hy,z*c,smul_smul _ _ _⟩)

theorem Cone.degree [Fintype A] (h : x ∈ Cone S) (hm : m > 0) :
    purePower m x ∈ Degrees S m := by
  by_contra hn
  obtain ⟨L,hl,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  have hp : PolyFn id (fun y => L (purePower m y)) := by
    refine PolyFn.linear (v := purePower m) (fun i => ?_) _
    exact PolyFn.prod (v := fun (y : A → ℂ) j => y (i j)) (fun j => PolyFn.var id _)
  apply hl
  refine hp.zero h ?_
  rintro _ (rfl|⟨y,hy,z,rfl⟩)
  · rw [pure_zero _ hm,map_zero]
  · have he : L (purePower m y) = 0 :=
      hk (Submodule.subset_span (Set.mem_image_of_mem _ hy))
    rw [pure_smul,map_smul,he,smul_zero]

theorem cone_iff [Fintype A] :
    x ∈ Cone S ↔ ∀ m > 0, purePower m x ∈ Degrees S m :=
  ⟨fun h _ hm => Cone.degree h hm,Cone.of_degrees⟩

theorem Cone.map {F : (A → ℂ) → B → ℂ} (h : x ∈ Cone S)
    (hp : ∀ i, PolyFn id (fun x => F x i)) (h₀ : F 0 = 0)
    (hs : ∀ y (z : ℂ), F (z • y) = z • F y) (hf : ∀ y ∈ S, F y ∈ Cone T) :
    F x ∈ Cone T := by
  refine zClosure_map (c := id) (d := id) (F := F) hp h ?_
  rintro _ (rfl|⟨y,hy,z,rfl⟩)
  · rw [h₀]; exact Cone.zero _
  · rw [hs]; exact Cone.scale (hf _ hy) _

theorem eval_star (p : MvPolynomial A ℂ) (x : A → ℂ) :
    eval x (MvPolynomial.map (starRingEnd ℂ) p) = star (eval (fun i => star (x i)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,star_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,map_X,eval_X,map_mul,eval_X,star_mul,
      star_star,mul_comm]

theorem Cone.reversed {T : Set (A → ℂ)} (h : x ∈ Cone S)
    (hf : ∀ y ∈ S, (fun i => star (y i)) ∈ Cone T) :
    (fun i => star (x i)) ∈ Cone T := by
  intro p hp
  have he := h (MvPolynomial.map (starRingEnd ℂ) p)
  simp only [id_eq,eval_star,star_eq_zero] at he
  apply he
  rintro _ (rfl|⟨y,hy,z,rfl⟩)
  · simpa using (Cone.zero T : ∀ q, _ → _) p hp
  · have e : (fun i => star ((z • y) i)) = star z • (fun i => star (y i)) := by
      funext i; simp
    rw [e]
    exact Cone.scale (hf y hy) (star z) p hp

end Holant.Replica

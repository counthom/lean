import Holant.ResidualRegularSpaces

/-!
# Specialization of a varying concrete matrix algebra

The concrete multiplication table is recovered by solving against a
basis of the varying subspace. The operator is likewise recovered from
the equations for moving a matrix through the local tensor. No regular
choice of vector-space tensor frames on the atoms is required.
-/

namespace Holant.Residual.Detector
open Matrix Module Classical Polynomial
noncomputable section

variable {K I W U D : Type} [Field K] {s : Set K} {z : K}

theorem Regular.congr {A B : K → Matrix W I K}
    (h : Regular s z A) (he : ∀ t ∈ insert z s, A t = B t) : Regular s z B := by
  obtain ⟨P,u,hu,hp⟩ := h
  exact ⟨P,u,hu,fun t ht => by rw [← he _ ht, hp _ ht]⟩

/-- All products of the matrices represented by the columns of a frame. -/
def products {R : Type} [CommRing R] [Fintype W] (F : Matrix (W × W) I R) :
    Matrix (W × W) (I × I) R :=
  Matrix.of fun x i => ∑ y, F (x.1,y) i.1 * F (y,x.2) i.2

theorem Regular.products [Fintype W] {A : K → Matrix (W × W) I K}
    (h : Regular s z A) : Regular s z (fun t => Detector.products (A t)) := by
  obtain ⟨P,u,hu,hp⟩ := h
  refine ⟨Detector.products P, u*u, by rw [eval_mul, hu, one_mul], fun t ht => ?_⟩
  have he (x i) : (P x i).eval t = u.eval t * A t x i :=
    congrArg (fun M => M x i) (hp t ht)
  ext x i
  simp only [atPoint_apply, Detector.products, Matrix.of_apply, eval_finsetSum, eval_mul,
    Matrix.smul_apply, smul_eq_mul, he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype D] [Fintype W]

structure Realization (D W K : Type) [Fintype D] [Fintype W] [Field K] where
  repr : Matrix D D K →ₗ[K] Matrix W W K
  injective : Function.Injective repr
  mul : ∀ X Y, repr (X * Y) = repr X * repr Y

namespace Realization
variable (A : Realization D W K)

def ambient : Matrix D D K →ₗ[K] (W × W → K) where
  toFun X p := A.repr X p.1 p.2
  map_add' X Y := by rw [map_add]; rfl
  map_smul' c X := by rw [map_smul]; rfl

theorem faithful : Function.Injective A.ambient := fun _ _ h =>
  A.injective (Matrix.ext fun i j => congrFun h (i,j))

def space := LinearMap.range A.ambient

variable (b : AlgebraBasis I D K)

def frame : Matrix (W × W) I K := Matrix.of fun x i => A.ambient (b i) x

theorem frame_apply [Fintype I] (v : I → K) :
    A.frame b *ᵥ v = A.ambient (b.equivFun.symm v) := by
  rw [Basis.equivFun_symm_apply, map_sum]
  funext x
  simp only [Matrix.mulVec, dotProduct, frame, Matrix.of_apply, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

theorem frame_injective [Fintype I] : Function.Injective (A.frame b).mulVec := by
  intro x y he
  rw [frame_apply, frame_apply] at he
  exact b.equivFun.symm.injective (A.faithful he)

theorem frame_repr [Fintype I] (X : Matrix D D K) :
    A.frame b *ᵥ (fun i => b.repr X i) = A.ambient X := by
  rw [frame_apply]
  exact congrArg A.ambient (b.equivFun.symm_apply_apply X)

theorem table [Fintype I] :
    A.frame b * multiplicationTable b = products (A.frame b) := by
  ext x ij
  have he := congrFun (A.frame_repr b (b ij.1 * b ij.2)) x
  refine he.trans ?_
  change A.repr (b ij.1 * b ij.2) x.1 x.2 = _
  rw [A.mul, Matrix.mul_apply]
  rfl

/-- Change algebra coordinates by transporting any basis of the
abstract algebra along the change of its concrete subspace. -/
theorem move [DecidableEq W] (A' : Realization D W K) (S : Matrix (W × W) (W × W) K)
    (hu : IsUnit S) (hs : Submodule.map S.mulVecLin A.space = A'.space) :
    ∃ b' : AlgebraBasis I D K, A'.frame b' = S * A.frame b := by
  let f := LinearEquiv.ofInjective A.ambient A.faithful
  let g := LinearEquiv.ofInjective A'.ambient A'.faithful
  let h := Submodule.equivMapOfInjective S.mulVecLin (mulVec_injective_of_isUnit hu) A.space
  let e := (f.trans (h.trans (LinearEquiv.ofEq _ _ hs))).trans g.symm
  refine ⟨b.map e, Matrix.ext fun x i => ?_⟩
  rw [frame, Matrix.of_apply, Basis.map_apply]
  have he (v : A'.space) : A'.ambient (g.symm v) = v.val :=
    congrArg Subtype.val (g.apply_symm_apply v)
  exact congrFun (he _) x

variable [DecidableEq W] [DecidableEq D]

omit [DecidableEq D] in
theorem frames {A : K → Realization D W K} (h : RegularSpace s z (fun t => (A t).space)) :
    ∃ b : K → AlgebraBasis (D × D) D K, Regular s z (fun t => (A t).frame (b t)) := by
  obtain ⟨S,hs,_,he⟩ := h
  let b₀ := Matrix.stdBasis K D D
  have hb (t) : ∃ b : AlgebraBasis (D × D) D K, t ∈ insert z s →
      (A t).frame b = S t * (A z).frame b₀ := by
    by_cases ht : t ∈ insert z s
    · obtain ⟨b,hb⟩ := (A z).move b₀ (A t) _ (he _ ht).1 (he _ ht).2
      exact ⟨b,fun _ => hb⟩
    · exact ⟨b₀,fun h => (ht h).elim⟩
  choose b hb using hb
  exact ⟨b, (hs.mul (Regular.constant s z _)).congr (fun t ht => (hb t ht).symm)⟩

omit [DecidableEq D] [DecidableEq W] in
theorem regular_table [Fintype I] [DecidableEq I] {A : K → Realization D W K}
    {b : K → AlgebraBasis I D K} (h : Regular s z (fun t => (A t).frame (b t))) :
    Regular s z (fun t => multiplicationTable (b t)) :=
  h.solve h.products ((A z).frame_injective (b z)) (fun t _ => (A t).table (b t))

variable {A : K → Realization D W K} {b : K → AlgebraBasis I D K}
  {R T : K → Matrix U (W × W) K} {M : K → (Matrix D D K)ˣ}

/-- The linear equations for moving an element from one end of a lap
to the other determine its image on the atom algebra uniquely. -/
def Transfer (A : K → Realization D W K) (R T : K → Matrix U (W × W) K)
    (M : K → (Matrix D D K)ˣ) (t : K) :=
  ∀ X Y, R t *ᵥ (A t).ambient Y = T t *ᵥ (A t).ambient X ↔
    Y = (M t).val * X * (M t).inv

omit [DecidableEq W] in
theorem transport [Fintype I] [DecidableEq I] [Fintype U]
    (h : Regular s z (fun t => (A t).frame (b t))) (hR : Regular s z R)
    (hT : Regular s z T) (he : ∀ t ∈ insert z s, Transfer A R T M t) :
    Regular s z (fun t => automorphism (b t) (M t)) := by
  apply (hR.mul h).solve (hT.mul h)
  · intro x y hxy
    rw [← mulVec_mulVec, ← mulVec_mulVec, frame_apply, frame_apply] at hxy
    have hh := he z (Set.mem_insert _ _) 0 ((b z).equivFun.symm x - (b z).equivFun.symm y)
    rw [map_sub, mulVec_sub, hxy, sub_self, map_zero, mulVec_zero, Matrix.mul_zero,
      Matrix.zero_mul, sub_eq_zero] at hh
    exact (b z).equivFun.symm.injective (hh.mp rfl)
  · intro t ht
    rw [Matrix.mul_assoc]
    ext x i
    have hh := (he t ht (b t i) _).mpr rfl
    rw [← (A t).frame_repr (b t) ((M t).val * b t i * (M t).inv)] at hh
    exact congrFun hh x

theorem lap_trace [Nonempty D] [Fintype U]
    (h : RegularSpace s z (fun t => (A t).space)) (hR : Regular s z R)
    (hT : Regular s z T) (he : ∀ t ∈ insert z s, Transfer A R T M t)
    (hs : s.Infinite) {N : (Matrix D D K)ˣ} (hc : ∀ t ∈ s, M t = N)
    (hr : (Fintype.card D : K) ≠ 0) : N.val.trace = 0 ↔ (M z).val.trace = 0 := by
  obtain ⟨b,hb⟩ := frames h
  exact regular_trace (regular_table hb) (transport hb hR hT he) hs
    (fun t ht => by rw [hc _ ht]) rfl hr

end Realization
end
end Holant.Residual.Detector

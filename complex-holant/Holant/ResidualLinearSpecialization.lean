import Holant.ResidualTraceSpecialization

/-!
# Specializing matrix transports given by linear equations

A full-column-rank linear system at the limit gives a common polynomial
denominator by compression and the adjugate. Products of such systems
remain regular, and equality on infinitely many parameters persists.
-/

namespace Holant.Residual.Detector
open Matrix Module Classical Polynomial
noncomputable section

variable {K I J W U D : Type} [Field K] {s : Set K} {z : K}

def atPoint (A : Matrix I J K[X]) (t : K) := A.map (evalRingHom t)

theorem atPoint_apply (A : Matrix I J K[X]) (t : K) (i : I) (j : J) :
    atPoint A t i j = (A i j).eval t := rfl

theorem atPoint_mul [Fintype W] (A : Matrix I W K[X]) (B : Matrix W J K[X]) (t : K) :
    atPoint (A * B) t = atPoint A t * atPoint B t := Matrix.map_mul

theorem atPoint_smul (A : Matrix I J K[X]) (v : K[X]) (t : K) :
    atPoint (v • A) t = v.eval t • atPoint A t := by
  ext i j
  rw [atPoint_apply, Matrix.smul_apply, smul_eq_mul, eval_mul]
  rfl

theorem atPoint_C (A : Matrix I J K) (t : K) : atPoint (A.map C) t = A := by
  ext; rw [atPoint_apply, Matrix.map_apply, eval_C]

/-- At the limit z the common denominator is normalized to one.
It need not be nonzero at every point of the given set. -/
def Regular (s : Set K) (z : K) (F : K → Matrix I J K) : Prop :=
  ∃ (A : Matrix I J K[X]) (u : K[X]), u.eval z = 1 ∧
    ∀ t ∈ insert z s, atPoint A t = u.eval t • F t

namespace Regular

theorem constant (s : Set K) (z : K) (A : Matrix I J K) : Regular s z (fun _ => A) :=
  ⟨A.map C, 1, eval_one, fun t _ => by rw [atPoint_C, eval_one, one_smul]⟩

theorem polynomial (s : Set K) (z : K) (A : Matrix I J K[X]) : Regular s z (atPoint A) :=
  ⟨A, 1, eval_one, fun t _ => by rw [eval_one, one_smul]⟩

theorem mul [Fintype J] {F : K → Matrix I J K} {G : K → Matrix J W K}
    (h : Regular s z F) (g : Regular s z G) : Regular s z (fun t => F t * G t) := by
  obtain ⟨A, u, hu, ha⟩ := h
  obtain ⟨B, v, hv, hb⟩ := g
  refine ⟨A * B, u * v, by rw [eval_mul, hu, hv, one_mul], fun t ht => ?_⟩
  rw [atPoint_mul, ha _ ht, hb _ ht, eval_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem same {F G : K → Matrix I J K} (h : Regular s z F) (g : Regular s z G)
    (hs : s.Infinite) (he : ∀ t ∈ s, F t = G t) : F z = G z := by
  obtain ⟨A, u, hu, ha⟩ := h
  obtain ⟨B, v, hv, hb⟩ := g
  have hh : v • A = u • B := by
    refine Matrix.ext fun i j => ?_
    apply Polynomial.eq_of_infinite_eval_eq
    refine hs.mono fun t ht => ?_
    have ht' := Set.mem_insert_of_mem z ht
    change eval t _ = eval t _
    rw [← atPoint_apply, ← atPoint_apply, atPoint_smul, atPoint_smul, ha _ ht', hb _ ht',
      he t ht, smul_comm]
  have h0 := congrArg (fun M => atPoint M z) hh
  rwa [atPoint_smul, atPoint_smul, ha z (Set.mem_insert _ _), hb z (Set.mem_insert _ _),
    hu, hv, one_smul, one_smul, one_smul, one_smul] at h0

theorem left_inverse [Fintype W] [Fintype I] [DecidableEq I] {A : Matrix W I K}
    (h : Function.Injective A.mulVec) : ∃ T : Matrix I W K, T * A = 1 := by
  obtain ⟨T, ht⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' A)
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨LinearMap.toMatrix' T, Matrix.toLin'.injective ?_⟩
  rw [toLin'_mul, toLin'_one, Matrix.toLin'_toMatrix', ht]

variable [Fintype W] [Fintype I] [DecidableEq I]

theorem polynomial_solution (A : Matrix W I K[X]) (B : Matrix W J K[X])
    (h : Function.Injective (atPoint A z).mulVec) {P : K → Matrix I J K}
    (he : ∀ t ∈ insert z s, atPoint A t * P t = atPoint B t) :
    Regular s z P := by
  obtain ⟨T, ht⟩ := left_inverse h
  let L := T.map C * A
  let R := T.map C * B
  have hl (t) : atPoint L t = T * atPoint A t := by rw [show L = _ from rfl, atPoint_mul, atPoint_C]
  have hr (t) : atPoint R t = T * atPoint B t := by rw [show R = _ from rfl, atPoint_mul, atPoint_C]
  have hd (t) : L.det.eval t = (atPoint L t).det := RingHom.map_det (evalRingHom t) L
  have hx (t) : atPoint L.adjugate t = (atPoint L t).adjugate := RingHom.map_adjugate (evalRingHom t) L
  refine ⟨L.adjugate * R, L.det, by rw [hd, hl, ht, det_one], fun t hts => ?_⟩
  rw [atPoint_mul, hx, hr, ← he _ hts, ← Matrix.mul_assoc T, ← hl, ← Matrix.mul_assoc,
    adjugate_mul, Matrix.smul_mul, Matrix.one_mul, hd]

/-- A rectangular linear solve with a unique solution at the limit.
The two input matrices may themselves have been obtained by previous solves. -/
theorem solve {A : K → Matrix W I K} {B : K → Matrix W J K} {P : K → Matrix I J K}
    (ha : Regular s z A) (hb : Regular s z B) (h : Function.Injective (A z).mulVec)
    (he : ∀ t ∈ insert z s, A t * P t = B t) :
    Regular s z P := by
  obtain ⟨U, u, hu, hU⟩ := ha
  obtain ⟨V, v, hv, hV⟩ := hb
  apply polynomial_solution (v • U) (u • V)
  · rw [atPoint_smul, hU _ (Set.mem_insert _ _), hu, hv, one_smul, one_smul]; exact h
  · intro t ht
    rw [atPoint_smul, atPoint_smul, hU _ ht, hV _ ht, Matrix.smul_mul, Matrix.smul_mul,
      he _ ht, smul_comm]

end Regular

variable [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

def multiplicationTable (b : AlgebraBasis I D K) : Matrix I (I × I) K :=
  Matrix.of fun k p => structureCoeffs b p.1 p.2 k

/-- It suffices to specialize the tables in any basis, which may change
with the parameter. The table and the transport can use different
systems of equations. -/
theorem regular_trace [Nonempty I] {b : K → AlgebraBasis I D K}
    {P : K → Matrix I I K} {M N : (Matrix D D K)ˣ}
    (hμ : Regular s z (fun t => multiplicationTable (b t))) (hP : Regular s z P)
    (hs : s.Infinite) (h : ∀ t ∈ s, P t = automorphism (b t) M)
    (h0 : P z = automorphism (b z) N) (hr : (Fintype.card D : K) ≠ 0) :
    M.val.trace = 0 ↔ N.val.trace = 0 := by
  obtain ⟨A, u, hu, ha⟩ := hμ
  obtain ⟨B, v, hv, hb⟩ := hP
  let μ (i j k : I) := A k (i,j)
  have he (t) (ht : t ∈ insert z s) (U) (he : P t = automorphism (b t) U) :
      Presents (b t) U μ B v t (u.eval t) := by
    constructor
    · exact fun i j k => congrArg (fun X => X k (i,j)) (ha t ht)
    · rw [← he]
      exact fun i j => congrArg (fun X => X i j) (hb t ht)
  exact specialize (b z) M μ B v hs
    (fun t ht => ⟨b t, _, he t (Set.mem_insert_of_mem _ ht) M (h t ht)⟩)
    (he z (Set.mem_insert _ _) N h0) (by rw [hu]; exact one_ne_zero)
    (by rw [hv]; exact one_ne_zero) hr

end
end Holant.Residual.Detector

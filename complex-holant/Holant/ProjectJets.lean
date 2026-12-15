import Holant.JetTransfer

/-!
# An idempotent and any finite tuple of accompanying data

An idempotent in the joint closure can be imposed before projecting
away a simultaneous change of coordinates, provided every positive
power on its slot is allowed with the same hidden coordinates.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant.Jets
open Classical Words

abbrev Slots (A I : Type) := (A × A) ⊕ I

variable {A I J R : Type} [Fintype A] [DecidableEq A] [CommRing R] [Algebra ℂ R]

def block (v : Slots A I → R) : Matrix A A R := of fun i j => v (.inl (i,j))

def attach (v : Slots A I → R) (M : Matrix A A R) : Slots A I → R :=
  Sum.elim (fun t => M t.1 t.2) (v ∘ Sum.inr)

def generic (A I : Type) : Matrix A A (MvPolynomial (Slots A I) ℂ) :=
  block (A := A) (I := I) X

def powers (A I : Type) [Fintype A] [DecidableEq A] (n : ℕ) :
    Slots A I → MvPolynomial (Slots A I) ℂ :=
  attach X (generic A I ^ (n+1))

theorem raised (n : ℕ) (v : Slots A I → R) :
    move (powers A I) n v = attach v (block v ^ (n+1)) := by
  have he : (aeval v).mapMatrix (generic A I) = block v := by
    ext i j
    exact aeval_X _ _
  funext t
  rcases t with ⟨i,j⟩|t
  · exact congrArg (fun M => M i j) ((map_pow (aeval v).mapMatrix
      (generic A I) (n+1)).trans (by rw [he]))
  exact aeval_X _ _

def conditions (A I : Type) [Fintype A] [DecidableEq A] :
    Ideal (MvPolynomial (Slots A I) ℂ) :=
  Ideal.span (Set.range fun t : A × A =>
    (generic A I ^ 2 - generic A I) t.1 t.2)

theorem solves (v : Slots A I → R) :
    Solution (conditions A I) v ↔ IsIdempotentElem (block v) := by
  have he : (aeval v).mapMatrix (generic A I) = block v := by
    ext i j
    exact aeval_X _ _
  have hs : (aeval v).mapMatrix (generic A I ^ 2 - generic A I) = block v ^ 2 - block v :=
    by rw [map_sub,map_pow,he]
  change conditions A I ≤ RingHom.ker (aeval v).toRingHom ↔ _
  rw [conditions,Ideal.span_le]
  constructor
  · intro h
    suffices block v ^ 2 - block v = 0 by rwa [sub_eq_zero,sq] at this
    rw [← hs]
    ext i j
    exact h (Set.mem_range_self (i,j))
  · rintro h _ ⟨⟨i,j⟩,rfl⟩
    rw [sq (block v),h.eq,sub_self] at hs
    exact congrArg (fun M => M i j) hs

theorem corrects_idempotent {x : Slots A I → ℂ} (hx : IsIdempotentElem (block x)) :
    Corrects (powers A I) (conditions A I) x := by
  intro B _ _ e he v hv _
  obtain ⟨d,hd,hz⟩ := he
  let M := block v
  have hm : e.mapMatrix M = block x := by ext i j; exact hv _
  have hn : (M^2-M)^d = 0 := by
    have hh : e.mapMatrix (M^2-M) = 0 := by rw [map_sub,map_pow,hm,sq,hx.eq,sub_self]
    ext i j
    exact Ideal.mem_bot.mp (hz ▸ matrix_pow_ideal (J := RingHom.ker e.toRingHom)
      (fun r s => congrArg (fun H => H r s) hh) d i j)
  let P := IdemLift.fix M d
  have hp : e.mapMatrix P = block x := by
    unfold P IdemLift.fix
    rw [map_sub,map_one,map_pow,map_sub,map_one,map_pow,hm]
    exact IdemLift.fixed hx hd
  refine ⟨attach v P,?_,(solves _).mpr (IdemLift.correct hn),?_⟩
  · rintro (⟨i,j⟩|t)
    · exact congrArg (fun H => H i j) hp
    exact hv _
  intro p h
  let Y (n : ℕ) := (M^d - P + 1)^n * P
  have hs : PolynomialSeq (fun n => aeval (Sum.elim v (attach v (Y n))) p) := by
    apply PolynomialSeq.test (x := fun n => Sum.elim v (attach v (Y n)))
    rintro (i|(⟨i,j⟩|t))
    · exact .const _
    · exact IdemLift.poly hn i j
    · exact .const _
  have hh : aeval (Sum.elim v (attach v (Y 0))) p = 0 := by
    apply hs.at_zero
    rintro (_|n) hpos
    · exact (lt_irrefl _ hpos).elim
    have hy : Y (n+1) = M^(d*(n+1)) := IdemLift.value hn _
    rw [hy]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hd (Nat.succ_pos n)).ne'
    rw [hj]
    exact (by have he := h j; rw [raised] at he; exact he)
  simpa only [Y,pow_zero,Matrix.one_mul] using hh

theorem project [Finite I] [Finite J] {V : Set (J ⊕ Slots A I → ℂ)} {x : Slots A I → ℂ}
    (hV : ∀ z ∈ V, ∀ n : ℕ, Sum.elim (z ∘ Sum.inl)
      (attach (erase z) (block (erase z) ^ (n+1))) ∈ V)
    (hx : x ∈ zClosure id (erase '' V)) (hp : IsIdempotentElem (block x)) :
    x ∈ zClosure id (erase '' {z ∈ zClosure id V | IsIdempotentElem (block (erase z))}) := by
  have hs : Stable V (powers A I) := by
    intro z hz n
    rw [raised]
    exact hV z hz n
  refine zClosure_mono (Set.image_mono ?_) (transfer hs hx (corrects_idempotent hp))
  intro z hz
  exact ⟨hz.1,(solves _).mp (mem_zeroLocus_iff.mp hz.2)⟩

end Holant.Jets

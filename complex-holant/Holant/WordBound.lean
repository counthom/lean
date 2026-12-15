import Holant.MatrixClosure

/-!
# One string of powers for all m-th powers

Minimize the height of the ideal of a prime set contained in the
closure of a single admissible string. Every further prime cyclic factor
preserves the closure. No finiteness of the set of letters is assumed.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant.Words
open Classical

variable {A : Type} [Fintype A] [DecidableEq A] {M N : Sq A}
  {D S T : Set (Sq A)} {w : Word A} {m : ℕ}

def Letters (D : Set (Sq A)) (w : Word A) := ∀ t ∈ w, t.1 ∈ D

theorem add_prefix (flag : Bool) (n : ℕ) (M : Sq A) (h : N ∈ wordClosure w) :
    (if flag then M^n else M) * N ∈ wordClosure ((M,flag)::w) := by
  let X := if flag then M^n else M
  refine zClosure_map (F := (X * ·)) (c := entries) (d := entries) (poly_left X) h ?_
  rintro _ ⟨z,Y,hy,rfl⟩
  rw [Matrix.mul_smul]
  exact scaled (S := products ((M,flag)::w)) ⟨n,Y,hy,rfl⟩ z

def GoodPower (m : ℕ) (M : Sq A) := ∃ z : ℂ, z ≠ 0 ∧
  PrimeSet entries (Set.range fun n : ℕ => ((z • M)^m)^n)

def Uniform (D : Set (Sq A)) (m : ℕ) := ∀ M ∈ D, GoodPower m M

structure Packet (D S : Set (Sq A)) : Prop where
  prime : PrimeSet entries S
  one : 1 ∈ S
  word : ∃ w, Letters D w ∧ S ⊆ wordClosure w

theorem Packet.first (D : Set (Sq A)) : Packet D {1} := by
  refine ⟨⟨⟨1,rfl⟩,fun p q h => ?_⟩,rfl,⟨[],by simp [Letters],?_⟩⟩
  · simpa only [Set.forall_mem_singleton,mul_eq_zero] using h
  · exact fun _ h => actual (S := products []) h

theorem Packet.append (h : Packet D S)
    {z : ℂ} (ht : PrimeSet entries (Set.range fun n : ℕ => ((z • M)^m)^n))
    (hm : M^m ∈ D) :
    Packet D (Set.image2 (· * ·) (Set.range fun n : ℕ => ((z • M)^m)^n) S) := by
  refine ⟨ht.product h.prime poly_right poly_left,⟨_,Set.mem_range_self 0,1,h.one,by simp⟩,?_⟩
  obtain ⟨w,hw,hs⟩ := h.word
  refine ⟨(M^m,true)::w,?_,?_⟩
  · intro t h
    rcases List.mem_cons.mp h with rfl|h
    · exact hm
    exact hw _ h
  rintro _ ⟨_,⟨n,rfl⟩,Y,hy,rfl⟩
  dsimp only
  rw [smul_pow,smul_pow,Matrix.smul_mul]
  exact cone_scale (add_prefix true n (M^m) (hs hy)) _

theorem minimal_packet (D : Set (Sq A)) :
    ∃ S, Packet D S ∧ ∀ T, Packet D T → S ⊆ T → T ⊆ zClosure entries S := by
  have he : ∃ d : ℕ, ∃ S, Packet D S ∧ measure entries S = d :=
    ⟨_,_,Packet.first D,rfl⟩
  obtain ⟨S,hs,hS⟩ := Nat.find_spec he
  exact ⟨S,hs,fun T ht hst => hs.prime.stable ht.prime hst
    (hS.trans_le (Nat.find_min' he ⟨T,ht,rfl⟩))⟩

theorem unit_word (hd : ∀ X ∈ D, ∀ Y ∈ D, X*Y ∈ D) (hm : 0 < m)
    (hu : Uniform D m) :
    ∃ w : Word A, Letters D w ∧ 1 ∈ wordClosure w ∧
      ∀ X ∈ cone D, X^m ∈ wordClosure w := by
  obtain ⟨S,hs,hS⟩ := minimal_packet D
  obtain ⟨w,hw,hsw⟩ := hs.word
  refine ⟨w,hw,hsw hs.one,fun X hx => ?_⟩
  have hp (Y : Sq A) (hy : Y ∈ D) : Y^m ∈ wordClosure w := by
    obtain ⟨z,hz,ht⟩ := hu Y hy
    have h₀ : Y^m ∈ D := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact pow_pos hd hy n
    have hh := hS _ (hs.append ht h₀)
      (fun U hU => ⟨_,Set.mem_range_self 0,U,hU,by simp⟩)
    have h₁ : (z • Y)^m ∈ zClosure entries S :=
      hh ⟨_,Set.mem_range_self 1,1,hs.one,by simp⟩
    have h₂ : (z • Y)^m ∈ wordClosure w :=
      fun p hp => h₁ p (fun _ h => hsw h p hp)
    rw [smul_pow] at h₂
    simpa only [inv_smul_smul₀ (pow_ne_zero _ hz)] using!
      cone_scale (S := products w) h₂ (z^m)⁻¹
  refine zClosure_map (F := fun Y : Sq A => Y^m) (c := entries) (d := entries)
    (poly_pow m) hx ?_
  rintro _ ⟨z,Y,hy,rfl⟩
  rw [smul_pow]
  exact cone_scale (S := products w) (hp Y hy) _

end Holant.Words

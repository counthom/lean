import Holant.CopyEquations

/-!
# Lifting exact copy multiplication from joint closure

The rows of the two frame matrices can be chosen freely. The only
required moves on the multiplication are contractions, matrix products
and nonnegative powers. The cup and every companion variable are kept.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant.Jets.Multiplication
open Classical Words

abbrev Choice (A I : Type) := List ℕ × Matrix A A (MvPolynomial (Data A I) ℂ) ×
  Matrix A A (MvPolynomial (Data A I) ℂ)

variable {A R I J : Type} [Fintype A] [DecidableEq A] [CommRing R] [Algebra ℂ R]

def operations (A I : Type) [Fintype A] [DecidableEq A] (c : Choice A I) :=
  point (sequence (cup (uni A I)) (letters (uni A I)) c.1)
    (cup (uni A I)) c.2.1 c.2.2 (rest (uni A I))

theorem move_eq (c : Choice A I) (z : Data A I → R) :
    move (operations A I) c z = point (sequence (cup z) (letters z) c.1)
      (cup z) ((aeval z).mapMatrix c.2.1) ((aeval z).mapMatrix c.2.2) (rest z) := by
  have hh := image_sequence (aeval z).toRingHom (cup (uni A I)) (letters (uni A I)) c.1
  rw [read_letters,show (aeval z).toRingHom.mapMatrix (cup (uni A I)) = cup z from read_cup z] at hh
  funext t
  rcases t with ⟨i,j,k⟩|(⟨j,k⟩|(⟨j,k⟩|(⟨j,k⟩|t)))
  · exact congrArg (fun L => L i j k) hh
  · exact congrArg (fun M => M j k) (read_cup z)
  · rfl
  · rfl
  · exact read_rest z _

theorem corrects (x : I → ℂ) :
    Corrects (operations A I) (relations A I) (point (copy A ℂ) 1 1 1 x) := by
  intro B _ _ e he v hv onto
  have hl : Close e (letters v) := by
    funext i
    ext j k
    exact hv (.inl (i,j,k))
  have hc : e.mapMatrix (cup v) = 1 := by
    ext i j
    exact hv (.inr (.inl (i,j)))
  obtain ⟨n,U,V,hu,hw,hU,hV,ht⟩ := exact_copy hl he
  let L := step^[n] (letters v)
  have hn : Close e L := by
    unfold L
    clear ht
    induction n with
    | zero => exact hl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.next he
  refine ⟨point L (cup v) U V (rest v),?_,(solution_iff _).mpr ⟨hu,hw,ht⟩,?_⟩
  · rintro (⟨i,j,k⟩|(⟨j,k⟩|(⟨j,k⟩|(⟨j,k⟩|t))))
    · exact congrArg (fun M => M i j k) hn
    · exact congrArg (fun M => M j k) hc
    · exact congrArg (fun M => M j k) hU
    · exact congrArg (fun M => M j k) hV
    · exact hv (.inr (.inr (.inr (.inr t))))
  intro p h
  let f (T : Letters A B) := aeval (Sum.elim v (point T (cup v) U V (rest v))) p
  apply interpolation he hc hl n f
  · intro T hT
    apply PolynomialSeq.test (x := fun m => Sum.elim v (point (T m) (cup v) U V (rest v)))
    rintro (t|⟨i,j,k⟩|t)
    · exact .const _
    · exact hT i j k
    · exact .const _
  intro l
  have frame (M : Matrix A A B) :
      ∃ H, (aeval (R := ℂ) v).mapMatrix H = M := by
    choose g hg using fun i j => onto (M i j)
    exact ⟨of g,by ext i j; exact hg i j⟩
  obtain ⟨T,hT⟩ := frame U
  obtain ⟨W,hW⟩ := frame V
  have hh := h (l,T,W)
  rw [move_eq] at hh
  simp only [hT,hW] at hh
  exact hh

def Flexible (S : Set (J ⊕ Data A I → ℂ)) :=
  ∀ z ∈ S, ∀ (l : List ℕ) (U V : Sq A), Sum.elim (z ∘ Sum.inl)
    (point (sequence (cup (erase z)) (letters (erase z)) l)
      (cup (erase z)) U V (rest (erase z))) ∈ S

theorem lift [Finite I] [Finite J] {S : Set (J ⊕ Data A I → ℂ)}
    (hs : Flexible S) {x : I → ℂ}
    (hx : point (copy A ℂ) 1 1 1 x ∈ zClosure id (erase '' S)) :
    point (copy A ℂ) 1 1 1 x ∈
      zClosure id (erase '' {z ∈ zClosure id S | Exact (erase z)}) := by
  have h : Stable S (operations A I) := by
    intro z hz c
    rw [move_eq]
    exact hs z hz _ _ _
  refine zClosure_mono (Set.image_mono ?_) (transfer h hx (corrects x))
  exact fun z hz => ⟨hz.1,(solution_iff _).mp (mem_zeroLocus_iff.mp hz.2)⟩

end Holant.Jets.Multiplication

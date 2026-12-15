import Holant.CopyPowers

/-!
# Copy equations in a free auxiliary frame

The actual data are the multiplication, the cup and any finite list
of further coordinates. The two auxiliary matrices record a choice of
frame when the multiplication is exact.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant.Jets.Multiplication
open Classical Words

abbrev Data (A I : Type) := (A × A × A) ⊕ (A × A) ⊕ (A × A) ⊕ (A × A) ⊕ I

variable {A R I : Type} [Fintype A] [DecidableEq A] [CommRing R]

def point (L : Letters A R) (C U V : Matrix A A R) (x : I → R) : Data A I → R :=
  Sum.elim (fun t => L t.1 t.2.1 t.2.2)
    (Sum.elim (fun t => C t.1 t.2) (Sum.elim (fun t => U t.1 t.2)
      (Sum.elim (fun t => V t.1 t.2) x)))

def letters (z : Data A I → R) : Letters A R := fun i => of fun j k => z (.inl (i,j,k))
def cup (z : Data A I → R) := of fun i j => z (.inr (.inl (i,j)))
def toFrame (z : Data A I → R) := of fun i j => z (.inr (.inr (.inl (i,j))))
def ofFrame (z : Data A I → R) := of fun i j => z (.inr (.inr (.inr (.inl (i,j)))))
def rest (z : Data A I → R) (i : I) := z (.inr (.inr (.inr (.inr i))))

def Exact (z : Data A I → R) :=
  toFrame z * ofFrame z = 1 ∧ ofFrame z * toFrame z = 1 ∧
  ∀ i, letters z i = toFrame z * column (ofFrame z) i * ofFrame z

def discrepancy (z : Data A I → R) : A ⊕ Bool → Matrix A A R :=
  Sum.elim (fun i => letters z i - toFrame z * column (ofFrame z) i * ofFrame z)
    (fun b => if b then toFrame z * ofFrame z - 1 else ofFrame z * toFrame z - 1)

def relations (A I : Type) [Fintype A] [DecidableEq A] :
    Ideal (MvPolynomial (Data A I) ℂ) :=
  Ideal.span (Set.range fun t : (A ⊕ Bool) × A × A =>
    discrepancy (X : Data A I → MvPolynomial (Data A I) ℂ) t.1 t.2.1 t.2.2)

variable [Algebra ℂ R] (z : Data A I → R)

abbrev uni (A I : Type) := (X : Data A I → MvPolynomial (Data A I) ℂ)

theorem read_letters : image (aeval z).toRingHom (letters (uni A I)) = letters z := by
  funext i
  ext j t
  exact aeval_X _ _

theorem read_cup : (aeval z).mapMatrix (cup (uni A I)) = cup z := by
  ext i j
  exact aeval_X _ _

omit [Fintype A] [DecidableEq A] in
theorem read_rest (i : I) : aeval z (rest (uni A I) i) = rest z i := aeval_X _ _

theorem read_defect (i : A ⊕ Bool) :
    (aeval z).mapMatrix (discrepancy (uni A I) i) = discrepancy z i := by
  have hu : (aeval z).mapMatrix (toFrame (uni A I)) = toFrame z := by ext; exact aeval_X _ _
  have hv : (aeval z).mapMatrix (ofFrame (uni A I)) = ofFrame z := by ext; exact aeval_X _ _
  rcases i with t|(_|_)
  · have hl : (aeval z).mapMatrix (letters (uni A I) t) = letters z t := congrFun (read_letters z) t
    have hc : (aeval z).mapMatrix (column (ofFrame (uni A I)) t) = column (ofFrame z) t := by
      ext i j
      change aeval z (diagonal _ i j) = _
      by_cases h : i = j <;> simp [h,column]
      exact congrArg (fun M => M j t) hv
    simp only [discrepancy,Sum.elim_inl,map_sub,hl,map_mul,hu,hv,hc]
  all_goals simp [discrepancy,map_sub,map_mul,hu,hv]

theorem solution_iff : Solution (relations A I) z ↔ Exact z := by
  change relations A I ≤ RingHom.ker (aeval z).toRingHom ↔ _
  rw [relations,Ideal.span_le]
  have he (t : A ⊕ Bool) (i j : A) :
      aeval z (discrepancy (uni A I) t i j) = discrepancy z t i j :=
    congrArg (fun M => M i j) (read_defect z t)
  constructor
  · intro h
    have hh (t) : discrepancy z t = 0 := by
      ext i j
      rw [← he]
      exact h (Set.mem_range_self (t,i,j))
    exact ⟨sub_eq_zero.mp (hh (.inr true)),sub_eq_zero.mp (hh (.inr false)),
      fun i => sub_eq_zero.mp (hh (.inl i))⟩
  · rintro ⟨h,g,r⟩ _ ⟨⟨t,i,j⟩,rfl⟩
    change aeval z (discrepancy (uni A I) t i j) = 0
    rw [he]
    rcases t with t|(_|_) <;> simp [discrepancy,h,g,r]

end Holant.Jets.Multiplication

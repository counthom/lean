import Std

/-!
Coordinate conventions for the proposed structural Holant theorem.
A gate has row index first. No adjoint operation on a signature set is assumed.
-/
namespace Holant

abbrev Gate (I R : Type) := I → I → R

variable {A B S U R : Type}

/-- A product across wires is a Kronecker factorisation. -/
def Factors [Mul R] (G : Gate (A × B) R) : Prop :=
  ∃ (L : Gate A R) (M : Gate B R), ∀ i l j k, G (i,l) (j,k) = L i j * M l k

/-- All two-by-two minors of the flattening with indices (i,j) and (l,k) vanish. -/
def MinorLaw [Mul R] (G : Gate (A × B) R) : Prop :=
  ∀ i l j k p r q s,
    G (i,l) (j,k) * G (p,r) (q,s) = G (i,r) (j,s) * G (p,l) (q,k)

theorem factors_iff_minorLaw [Lean.Grind.Field R] (G : Gate (A × B) R) :
    Factors G ↔ MinorLaw G := by
  constructor
  · rintro ⟨L, M, h⟩ i l j k p r q s
    simp only [h]
    grind
  · intro h
    by_cases hn : ∃ p r q s, G (p,r) (q,s) ≠ 0
    · obtain ⟨p, r, q, s, hp⟩ := hn
      refine ⟨fun i j => G (i,r) (j,s), fun l k => G (p,l) (q,k) / G (p,r) (q,s), ?_⟩
      intro i l j k
      specialize h i l j k p r q s
      grind
    · refine ⟨fun _ _ => 0, fun _ _ => 0, ?_⟩
      intro i l j k
      have hz : G (i,l) (j,k) = 0 := by
        apply Classical.byContradiction
        intro he
        exact hn ⟨i,l,j,k,he⟩
      grind

/-- Inverse realignment in the manuscript. The second input index is reversed. -/
def realign (K : Gate (U × U) R) : Gate (U × U) R :=
  fun x y => K (x.1,y.1) (y.2,x.2)

/-- The coefficient identity for a map commuting with conjugate transpose. -/
def StarPreserving (c : R → R) (K : Gate (U × U) R) : Prop :=
  ∀ i j k l, c (K (j,i) (l,k)) = K (i,j) (k,l)

def HermitianTable (c : R → R) (G : Gate U R) : Prop := ∀ x y, c (G y x) = G x y

theorem realign_hermitian_iff (c : R → R) (K : Gate (U × U) R) :
    HermitianTable c (realign K) ↔ StarPreserving c K := by
  constructor
  · exact fun h i j k l => h (i,l) (j,k)
  · exact fun h x y => h x.1 y.1 y.2 x.2

section Block

variable [Zero R] [DecidableEq S]

/-- Identity on the matrix indices of S tensored with a map on matrices over U. -/
def liftBlock (S : Type) [DecidableEq S] (K : Gate (U × U) R) :
    Gate ((S × U) × (S × U)) R :=
  fun x y => if x.1.1 = y.1.1 ∧ x.2.1 = y.2.1 then K (x.1.2,x.2.2) (y.1.2,y.2.2) else 0

/-- Swap the S components of the two output wires after realignment. -/
def unswap (S : Type) [DecidableEq S] (K : Gate (U × U) R) :
    Gate ((S × U) × (S × U)) R :=
  fun x y => realign (liftBlock S K) ((x.2.1,x.1.2),(x.1.1,x.2.2)) y

theorem unswap_entry (K : Gate (U × U) R) (a b d e : S) (i j k l : U) :
    unswap S K ((a,i),(b,l)) ((d,j),(e,k)) =
      if a = d ∧ b = e then K (i,j) (k,l) else 0 := by
  simp only [unswap, realign, liftBlock]
  grind

theorem unswap_hermitian (c : R → R) (hc : c 0 = 0) {K : Gate (U × U) R}
    (h : StarPreserving c K) : HermitianTable c (unswap S K) := by
  rintro ⟨⟨a,i⟩,⟨b,l⟩⟩ ⟨⟨d,j⟩,⟨e,k⟩⟩
  rw [unswap_entry, unswap_entry]
  by_cases ha : a = d
  · subst d
    by_cases hb : b = e
    · subst e
      simpa using h i j k l
    · simp [hb, Ne.symm hb, hc]
  · simp [ha, Ne.symm ha, hc]

/-- A fixed diagonal slice suffices. No normalised partial trace is needed. -/
theorem outer_of_unswap_factors [Mul R] (s : S) {K : Gate (U × U) R}
    (h : Factors (unswap S K)) :
    ∃ (v w : U × U → R), ∀ x y, K x y = v x * w y := by
  obtain ⟨L,M,he⟩ := h
  refine ⟨fun x => L (s,x.1) (s,x.2), fun y => M (s,y.2) (s,y.1), ?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩
  simpa [unswap_entry] using he (s,i) (s,l) (s,j) (s,k)

end Block
end Holant

import Holant.Alphabet

/-!
# Simultaneously adjoining classical tensors

A construction that can be performed after any extension retaining the
current names can be combined with any other such construction. The
quantifier over prior extensions matters, particularly for fresh names.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} {a : Bundle A} {b : Bundle B}
  {Γ Δ Λ : Menu} {k : Subfield ℂ} {x : A → ℂ} {y : B → ℂ}

class ConjField (k : Subfield ℂ) : Prop where
  closed : ∀ {z : ℂ}, z ∈ k → star z ∈ k

instance : ConjField algNumbers where
  closed {z} hz := by
    change star z ∈ algebraicClosure ℚ ℂ
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.algHom
      (Complex.conjAe.restrictScalars ℚ).toAlgHom (mem_algebraicClosure_iff.mp hz))

instance : ConjField ⊤ := ⟨fun _ => trivial⟩

theorem Extends.start (h : Γ.over k) : Extends k Γ Γ := ⟨.start h,List.Subset.refl _⟩

theorem Draw.keep (h : Draw k Γ a x) (e : Extends k Γ Δ) : Draw k Δ a x := Draw.mono e.keep h

def Adjoin (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (x : A → ℂ) : Prop :=
  ∀ ⦃Δ⦄, Extends k Γ Δ → ∃ Λ, Extends k Δ Λ ∧ Draw k Λ a x

theorem Draw.adjoin (h : Draw k Γ a x) : Adjoin k Γ a x :=
  fun _ r => ⟨_, .start r.over, h.keep r⟩

namespace Adjoin

theorem keep (h : Adjoin k Γ a x) (e : Extends k Γ Δ) : Adjoin k Δ a x :=
  fun _ r => h (e.trans r)

theorem realize (h : Adjoin k Γ a x) (hg : Γ.over k) :
    ∃ Δ, Extends k Γ Δ ∧ Draw k Δ a x := h (.start hg)

theorem over (h : Adjoin k Γ a x) (hg : Γ.over k) : ∀ i, x i ∈ k := by
  obtain ⟨Δ,r,d⟩ := h.realize hg
  exact d.over r.over

theorem pair (h : Adjoin k Γ a x) (g : Adjoin k Γ b y) :
    Adjoin k Γ (a ⊙ₕ b) (fun z => x z.1 * y z.2) := by
  intro Δ r
  obtain ⟨_,s,d⟩ := h r
  obtain ⟨_,t,f⟩ := g (r.trans s)
  exact ⟨_,s.trans t,.pair (d.keep t) f⟩

theorem together (h : Adjoin k Γ a x) (g : Adjoin k Γ b y) (hg : Γ.over k) :
    ∃ Δ, Extends k Γ Δ ∧ Draw k Δ a x ∧ Draw k Δ b y := by
  obtain ⟨Δ,r,d⟩ := h.realize hg
  obtain ⟨Λ,s,f⟩ := g r
  exact ⟨Λ,r.trans s,d.keep s,f⟩

theorem finite {I : Type} [Finite I] {U : I → Type} {v : ∀ i, Bundle (U i)}
    {t : ∀ i, U i → ℂ} (h : ∀ i, Adjoin k Γ (v i) (t i)) (hg : Γ.over k) :
    ∃ Δ, Extends k Γ Δ ∧ ∀ i, Draw k Δ (v i) (t i) := by
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ Δ, Extends k Γ Δ ∧ ∀ i ∈ s, Draw k Δ (v i) (t i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.start hg,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨_,r,d⟩ := ih
    obtain ⟨_,e,g⟩ := h i r
    refine ⟨_,r.trans e,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact g
    · exact (d j hj).keep e

theorem perm {e : A ≃ B} (h : Adjoin k Γ a x) (σ : a.Perm b e) :
    Adjoin k Γ b (fun j => x (e.symm j)) := by
  intro Δ r
  obtain ⟨_,s,d⟩ := h r
  exact ⟨_,s,.perm σ d⟩

theorem pointwise [Fintype A] (ha : Alphabet k Γ a) {z : A → ℂ}
    (h : Adjoin k Γ a x) (g : Adjoin k Γ a z) :
    Adjoin k Γ a (fun i => x i * z i) := by
  intro Δ r
  obtain ⟨_,s,d⟩ := h r
  obtain ⟨_,t,f⟩ := g (r.trans s)
  exact ⟨_,s.trans t,(d.keep t).pointwise (ha.keep (r.trans (s.trans t))) f⟩

theorem reverse [Fintype A] (ha : Alphabet k Γ a) (h : Adjoin k Γ a x) :
    Adjoin k Γ a.dual x := by
  intro Δ r
  obtain ⟨_,s,d⟩ := h r
  exact ⟨_,s,d.reverse (ha.keep (r.trans s))⟩

theorem reweight [Fintype A] (ha : Alphabet k Γ a) (h : Adjoin k Γ a x)
    (φ : ℂ →*₀ ℂ) (hk : ∀ z ∈ k, φ z ∈ k) :
    Adjoin k Γ a (φ ∘ x) := by
  intro Δ r
  obtain ⟨Λ,s,d⟩ := h r
  have hc := ha.keep (r.trans s)
  have he : Over k (diagonal (φ ∘ x)) := by
    intro i j
    rw [diagonal_apply]
    split
    · exact hk _ (d.over s.over _)
    · exact zero_mem _
  have f := Extends.power s.over (d.diagonal hc) (PowerPoint.diagonal_map φ x) he
  exact ⟨_,s.trans f,Has.readDiagonal (hc.keep f) (.named List.mem_cons_self)⟩

theorem conjugate [Fintype A] [ConjField k] (ha : Alphabet k Γ a) (h : Adjoin k Γ a x) :
    Adjoin k Γ a (fun i => star (x i)) :=
  h.reweight ha (starRingEnd ℂ).toMonoidWithZeroHom (fun _ hz => ConjField.closed hz)

theorem reciprocal [Fintype A] (ha : Alphabet k Γ a) (h : Adjoin k Γ a x) :
    Adjoin k Γ a (fun i => (x i)⁻¹) :=
  h.reweight ha invMonoidWithZeroHom (fun _ hz => k.inv_mem hz)

theorem support [Fintype A] (ha : Alphabet k Γ a) (h : Adjoin k Γ a x) :
    Adjoin k Γ a (fun i => if x i = 0 then 0 else 1) := by
  have hr := h.pointwise ha (h.reciprocal ha)
  convert hr using 1
  funext i
  split <;> simp_all

end Adjoin
end Holant

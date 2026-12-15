import Holant.RationalClosure
import Holant.OrbitMinimum

/-!
# Rational points of simultaneous orbits

Only finitely many physical types occur in a fixed menu. Specialize the
positive and negative change matrices together with the inverse of any
nonzero polynomial value. This proves density over the coefficient field.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant.Replica
open Classical

variable {A J : Type} {k : Subfield ℂ} {Γ : Menu} {z : J → ℂ}
  {a : Bundle A} {s : Specialization k z}

def used : {A : Type} → Bundle A → Finset Site
  | _, .empty => ∅
  | _, @Bundle.atom I n _ _ _ => {⟨I,n⟩}
  | _, .pair a b => used a ∪ used b

def sites (Γ : Menu) : Finset Site := Γ.toFinset.biUnion fun t => used t.slots

theorem used_subset (t : Table) (ht : t ∈ Γ) : used t.slots ⊆ sites Γ :=
  fun _ h => Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr ht,h⟩

abbrev Cells (Γ : Menu) := Σ t : ↥(sites Γ), Bool × t.val.ι × t.val.ι

def changeEntries (Γ : Menu) (g : Change) (i : Cells Γ) : ℂ :=
  g.atSlot i.1.val.ι i.1.val.name i.2.1 i.2.2.1 i.2.2.2

def Related (Γ : Menu) (s : Specialization k z) (g f : Change) : Prop :=
  ∀ t ∈ sites Γ, ∀ b, s.Mat (g.atSlot t.ι t.name b) (f.atSlot t.ι t.name b)

variable {g f : Change}

theorem Related.matrix (h : Related Γ s g f) (ha : used a ⊆ sites Γ) :
    s.Mat (g.matrix a) (f.matrix a) := by
  induction a with
  | empty => exact s.const_mat Over.one
  | @atom I n b _ _ => exact h ⟨I,n⟩ (ha (Finset.mem_singleton_self _)) b
  | pair a b ha' hb' =>
    exact (ha' (Finset.Subset.trans Finset.subset_union_left ha)).kron
      (hb' (Finset.Subset.trans Finset.subset_union_right ha))

theorem Related.table (h : Related Γ s g f) (hg : Γ.over k)
    (t : Table) (ht : t ∈ Γ) (i) : s.Rel (g.apply t i) (f.apply t i) :=
  Specialization.sum fun j =>
    (h.matrix (used_subset t ht) i j).mul (s.constant (hg t ht j))

theorem specialize_changes (h : ∀ i : Cells Γ, ∃ b, s.Rel (changeEntries Γ g i) b) :
    ∃ f, Related Γ s g f := by
  choose v hv using h
  let M := fun (t : Site) (b : Bool) => if h : t ∈ sites Γ then
    (Matrix.of fun i j => v ⟨⟨t,h⟩,b,i,j⟩) else (1 : Sq t.ι)
  have he (t : Site) (ht : t ∈ sites Γ) (b : Bool) :
      s.Mat (g.atSlot t.ι t.name b) (M t b) := by
    rw [show M t b = _ from dite_eq_left ht]
    exact fun i j => hv ⟨⟨t,ht⟩,b,i,j⟩
  have hp (t) : (M t true)ᵀ * M t false = 1 := by
    by_cases ht : t ∈ sites Γ
    · have h₁ : s.Mat (g.atSlot t.ι t.name true)ᵀ (M t true)ᵀ :=
        fun i j => he t ht true j i
      have hh := h₁.mul (he t ht false)
      rw [g.pairing] at hh
      exact hh.preserve Over.one
    · simp [M,ht]
  refine ⟨Change.both M hp,fun t ht b => ?_⟩
  rw [Change.both_apply]
  exact he t ht b

def slots (Γ : Menu) (v : Values Γ) (i : Positions Γ) := v i.1 i.2

theorem specialize_finite {U : Type*} [Finite U] (k : Subfield ℂ) [IsAlgClosed k]
    (x : U → ℂ) :
    ∃ (J : Type) (z : J → ℂ) (s : Specialization k z), ∀ i, ∃ y, s.Rel (x i) y := by
  let := Fintype.ofFinite U
  let e := Fintype.equivFin U
  obtain ⟨s⟩ := Specialization.exists_pt k (x ∘ e.symm)
  refine ⟨_,_,s,fun i => ⟨↑(s.pt (e i)),?_⟩⟩
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using (s.var (e i))

theorem orbit_dense [IsAlgClosed k] (hg : Γ.over k) :
    RationallyDense k (slots Γ) (orbit Γ) := by
  intro p hp x hx
  obtain ⟨g,rfl⟩ := hx
  let w : Values Γ := fun i => g.apply (Γ.get i)
  let a := aeval (slots Γ w) p
  let z : Cells Γ ⊕ Unit → ℂ := Sum.elim (changeEntries Γ g) (fun _ => a⁻¹)
  obtain ⟨_,_,s,hs⟩ := specialize_finite k z
  obtain ⟨f,hf⟩ := specialize_changes (Γ := Γ) (g := g) (s := s)
    (fun i => hs (.inl i))
  let y : Values Γ := fun i => f.apply (Γ.get i)
  have hr (i : Positions Γ) : s.Rel (slots Γ w i) (slots Γ y i) :=
    hf.table hg _ (List.get_mem Γ i.1) i.2
  have he := hp y ⟨f,rfl⟩ (fun i => (hr i).mem)
  change a = 0
  by_contra hn
  obtain ⟨c,hc⟩ := hs (.inr ())
  exact (Specialization.polynomial hr p).nonzero hc hn he

theorem orbit_specialize [IsAlgClosed k] (hg : Γ.over k) {v w : Values Γ}
    (hv : inOrbitClosure Γ v) (hr : ∀ i j, s.Rel (v i j) (w i j)) :
    inOrbitClosure Γ w :=
  (orbit_dense hg).specialize hv (s := s) (fun i => hr i.1 i.2)

end Holant.Replica

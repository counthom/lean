import Holant.LinkProjection
import Holant.DeltaTest

/-!
# No mixing within the component through identity

A whole class of related labels becomes a physical type. The determinant
of the inflated matrix is generically nonzero there, so the uniform
interaction identity holds at the equality gate itself. Its two partial
traces are identities, forcing the class to be a singleton.
-/

open Matrix
open scoped Kronecker ComplexOrder
noncomputable section
namespace Holant.Replica
open Classical Words

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle A}

theorem equalGate_test {m : ℕ} (hm : 0 < m)
    (h : Interaction.delta ((equalGate A)^m) = 0) : Subsingleton A := by
  have hi : IsIdempotentElem (equalGate A) := by
    unfold IsIdempotentElem equalGate
    rw [diagonal_mul_diagonal]
    congr 1
    ext ⟨i,j⟩
    by_cases he : i = j <;> simp [flat,one_apply,he]
  rw [hi.pow_eq hm.ne'] at h
  have hz : Interaction.defect (equalGate A) = 0 :=
    trace_conjTranspose_mul_self_eq_zero_iff.mp
      (by rw [(Interaction.hermitian (equalGate_self A)).eq]; exact h)
  constructor
  intro i j
  by_contra hij
  have hl : Interaction.left (equalGate A) i i = 1 := by
    simp [Interaction.left,equalGate,flat,one_apply]
  have hr : Interaction.right (equalGate A) j j = 1 := by
    simp [Interaction.right,equalGate,flat,one_apply]
  have := congrArg (fun M => M (i,j) (i,j)) hz
  simp only [Interaction.defect,Matrix.sub_apply,kroneckerMap_apply,hl,hr] at this
  simp [equalGate,flat,one_apply,hij] at this

def localized (e : B → A) (M : Sq A) : Sq (B × B) :=
  diagonal (fun r => M (e r.1) (e r.2))

omit [Fintype A] [Fintype B] [DecidableEq A] in
theorem localized_poly (e : B → A) : Residual.PolynomialMap entries entries (localized e) := by
  rintro ⟨i,j⟩
  change PolyFn entries (fun M => localized e M i j)
  by_cases h : i = j
  · subst j
    simp only [localized,diagonal_apply_eq]
    exact PolyFn.var _ (e i.1,e i.2)
  simp only [localized,diagonal_apply_ne _ h]
  exact PolyFn.const _ _

omit [Fintype B] in
theorem localized_eq (e : B → A) (he : Function.Injective e) (M : Sq A) :
    (embed e ⊗ₖ embed e)ᴴ * diagonal (flat M) * (embed e ⊗ₖ embed e) = localized e M := by
  rw [embed_kron,← restrictGate,embed_restrict,submatrix_diagonal _ _ (he.prodMap he)]
  rfl

variable [IsAlgClosed k] [ConjField k]

theorem unmixed (hc : CopyCone k Γ a) (hq : NoQ k Γ) (hg : Γ.over k) (i : A) :
    Subsingleton {j // links k Γ a i j} := by
  let p := links k Γ a i
  let B := Subtype p
  let e : B → A := Subtype.val
  have hn : Nonempty B := ⟨⟨i,(link_equiv hc).refl i⟩⟩
  obtain ⟨Λ,g,ht⟩ := hc.blocks hg i
  rw [← Cut.project] at ht
  obtain ⟨Δ,b,f,hl,hr⟩ := Extends.image g.over (Cut.E_over p k).1
    (Cut.E_over p k).2 (Cut.retract p) ht
  obtain ⟨m,hm,hd⟩ := (hq.later (g.trans f).reach).uniform_delta f.over b b
  have hv (M) (hM : M ∈ Neutral k Γ a) (hu : IsUnit (localized e M)) :
      Interaction.delta ((localized e M)^m) = 0 := by
    have hh := (hc.inflate (Neutral.cone hM)).keep (g.trans f)
    have h := ((coneMap_of_has (Draw.tensorMap hr hr)).mul hh).mul
      (coneMap_of_has (Draw.tensorMap hl hl))
    change ConeMap k Δ (b ⊙ₕ b) (b ⊙ₕ b) (((embed e)ᴴ ⊗ₖ (embed e)ᴴ) * diagonal (flat M) * (embed e ⊗ₖ embed e)) at h
    rw [← conjTranspose_kronecker,
      localized_eq _ Subtype.val_injective] at h
    simpa only [mul_one] using hd 1 _ h hu
  obtain ⟨X,hx,hX⟩ := hc.covers
  have hu : IsUnit (localized e X) := by
    rw [localized,isUnit_diagonal,Pi.isUnit_iff]
    intro t
    exact isUnit_iff_ne_zero.mpr (hX _ _ ((link_equiv hc).trans
      ((link_equiv hc).symm t.1.property) t.2.property))
  have hdense := (Neutral.prime hc.wire).dense
    (PolyFn.det (F := localized e) fun u v => localized_poly e (u,v))
    ⟨X,hx,((isUnit_iff_isUnit_det _).mp hu).ne_zero⟩
  have hh := (Interaction.poly_delta m (localized_poly e)).zero
    (hdense (mem_zClosure (Neutral.one hc.wire))) fun M h =>
      hv M h.1 ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h.2))
  have he : localized e 1 = equalGate B := by
    unfold localized equalGate
    congr 1
    ext ⟨u,v⟩
    simp [e,flat,one_apply,Subtype.val_inj]
  rw [he] at hh
  exact equalGate_test hm hh

theorem links_iff (hc : CopyCone k Γ a) (hq : NoQ k Γ) (hg : Γ.over k) (i j : A) :
    links k Γ a i j ↔ i = j := by
  constructor
  · intro h
    exact congrArg Subtype.val ((unmixed hc hq hg i).elim ⟨i,(link_equiv hc).refl i⟩ ⟨j,h⟩)
  rintro rfl
  exact (link_equiv hc).refl _

theorem CopyCone.labels [Nonempty A] (hc : CopyCone k Γ a) (hq : NoQ k Γ) (hg : Γ.over k) :
    ∃ (Δ : Menu) (n : ℕ), Extends k Γ Δ ∧ Labels k Δ n a (Cut.fiber id) := by
  have he : paired k Γ a = fun j => id j.1 = id j.2 := by
    funext j
    exact propext (links_iff hc hq hg j.1 j.2)
  have ht := hc.test hg
  rw [he] at ht
  exact Cut.labels id Function.surjective_id hg ht

end Holant.Replica

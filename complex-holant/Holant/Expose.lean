import Holant.WireMaps
import Holant.Top

/-!
# Exposing the return map and its limit

The successive constructions keep all old names. Only the return matrix
and its spectral projection must have coefficients in the base field,
not the orthonormal coordinates in which the analysis is performed.
-/
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} {a : Bundle A} {b : Bundle B} {k : Subfield ℂ} {Γ : Menu}
    [Fintype A] [DecidableEq A] {M N : Sq A}

omit [DecidableEq A] in
theorem SupportProjection.unique (h : SupportProjection M N) {T : Sq A}
    (ht : SupportProjection M T) : N = T := by
  obtain ⟨X,hx⟩ := h.factors
  obtain ⟨Y,hy⟩ := ht.factors
  have he : N * T = T := by rw [← hy, ← Matrix.mul_assoc, h.fixes]
  have hf : T * N = N := by rw [← hx, ← Matrix.mul_assoc, ht.fixes]
  have hg := congrArg Matrix.conjTranspose hf
  rwa [conjTranspose_mul, ht.hermitian.eq, h.hermitian.eq, he, eq_comm] at hg

theorem Extends.support (hg : Γ.over k) (h : Has k Γ a M) (hm : M.IsHermitian) :
    ∃ T : Sq A, SupportProjection M T ∧ Extends k Γ (arrow a a T :: Γ) := by
  obtain ⟨T,ht,hr⟩ := (Reach.start hg).hermitianSupport h hm
  exact ⟨T,ht,hr,List.subset_cons_of_subset _ (List.Subset.refl _)⟩

theorem Extends.supportOf (hg : Γ.over k) (h : Has k Γ a M) (hm : M.IsHermitian)
    (hn : SupportProjection M N) : Extends k Γ (arrow a a N :: Γ) := by
  obtain ⟨_,ht,hr⟩ := Extends.support hg h hm
  rwa [hn.unique ht]

variable [IsAlgClosed k]

theorem Over.limit (h : Over k M) (hm : M.PosSemidef)
    (hb : ∀ i, hm.1.eigenvalues i ≤ 1) (ht : Tendsto (fun n : ℕ => M ^ n) atTop (𝓝 N)) :
    Over k N := by
  rw [tendsto_nhds_unique ht (power_limit_formula hm hb)]
  simpa only [Complex.ofReal_re] using h.spectral hm.1
    (fun z => if z.re = 1 then 1 else 0) (by intro i; split <;> simp)

theorem Extends.inverseQuarter (hg : Γ.over k) (h : Has k Γ a M) (hp : M.PosDef) :
    ∃ Δ, Extends k Γ Δ ∧ Has k Δ a (quarter M)⁻¹ := by
  have e := Extends.sqrt hg h hp.posSemidef
  have d := Extends.sqrt (a := a) e.over (.named List.mem_cons_self) (pd_sqrt hp).posSemidef
  have f := Extends.inv (a := a) d.over (.named List.mem_cons_self) (quarter_pos hp).isUnit
  exact ⟨_, (e.trans d).trans f, .named List.mem_cons_self⟩

variable [Fintype B] [DecidableEq B] [Fintype I] {F : I → Matrix B A ℂ}

theorem Extends.normalization (hg : Γ.over k) (h : HasMap k Γ (ends b) (ends a) (kraus F))
    (ha : (marginalA F).PosDef) (hb : (marginalB F).PosDef) :
    ∃ Δ, Extends k Γ Δ ∧ Has k Δ (ends a) (gramOp (normalized F)) := by
  obtain ⟨Δ,e,u⟩ := Extends.inverseQuarter hg h.krausAdj.act_one ha
  obtain ⟨Λ,f,v⟩ := Extends.inverseQuarter e.over (h.keep e).act_one hb
  have hn : HasMap k Λ (ends b) (ends a) (kraus (normalized F)) := by
    rw [normalized_eq]
    exact ((Has.sandwich v (quarter_pos hb).inv.isHermitian).mul (h.keep (e.trans f))).mul
      (Has.sandwich (u.keep f) (quarter_pos ha).inv.isHermitian)
  exact ⟨Λ,e.trans f,hn.krausAdj.mul hn⟩

theorem Coordinates.expose {P : Sq A} {Q : Sq B} {d : SectorAtoms F P Q} (c : Coordinates d)
    (hg : Γ.over k) (h : Has k Γ (ends a) (gramOp F)) :
    Extends k Γ (arrow (ends a) (ends a) c.top :: Γ) :=
  Extends.power hg h c.limit.2.1
    ((h.over hg).limit (gramOp_psd F) d.balanced.eigen_le_one c.limit.1)

end Holant

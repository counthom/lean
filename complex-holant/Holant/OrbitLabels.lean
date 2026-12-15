import Holant.OrbitOperators

/-!
# Keeping a copied label through an arbitrary reduction

The positive pins give the columns of the moving basis. The negative
pins give the rows of its inverse, by the closed pairings. A single
image rule on the identity makes the original label coordinates available
again, even when the old label was a bundle.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ Δ : Menu} {v : Values Γ} {A B : Type} {a b : Bundle A} {c d : Bundle B}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {k : Subfield ℂ}

structure Pull (k : Subfield ℂ) (Γ : Menu) (v : Values Γ) (a : Bundle A)
    (Δ : Menu) (b : Bundle A) : Prop where
  keep : changed Γ v ⊆ Δ
  basis : ∃ T : Values Γ → Sq A, PolyMatrix (coords Γ) T ∧
    HasMap k Δ b a (T v) ∧ ∀ g, T (moved Γ g) * g.matrix a = 1

theorem Pull.pair (h : Pull k Γ v a Δ b) (f : Pull k Γ v c Δ d) :
    Pull k Γ v (a ⊙ₕ c) Δ (b ⊙ₕ d) := by
  obtain ⟨T,ht,t,e⟩ := h.basis
  obtain ⟨S,hs,s,u⟩ := f.basis
  refine ⟨h.keep,_,ht.kron hs,Draw.tensorMap t s,fun g => ?_⟩
  rw [Change.matrix,← mul_kronecker_mul,e,u,one_kronecker_one]

theorem Pull.fixed (h : Pull k Γ v a Δ b) {x : A → ℂ}
    (hv : inOrbitClosure Γ v) (hx : Draw k Γ a x) : Draw k Δ b x := by
  obtain ⟨T,ht,t,e⟩ := h.basis
  obtain ⟨F,hF,hx'⟩ := source_replay hx
  apply Draw.without_change (Draw.applyRight (a := a) t ((hF.draw v).mono h.keep))
  intro i
  have hp : PolyFn (coords Γ) (fun w => ∑ j, T w i j * F w j) :=
    PolyFn.sum fun j => (ht i j).mul (hF.poly j)
  apply hp.equal (.const _ (x i)) hv
  rintro _ ⟨g,rfl⟩
  change (T (moved Γ g) *ᵥ F (moved Γ g)) i = x i
  rw [hF.equiv,hx',Change.run_eq,mulVec_mulVec,e,one_mulVec]

omit [DecidableEq A] in
theorem pin_basis (p : ∀ i, Draw k Γ a (delta i)) :
    ∃ T : Values Γ → Sq A, PolyMatrix (coords Γ) T ∧
      (∀ w i, Draw k (changed Γ w) a (fun j => T w j i)) ∧
      ∀ g, T (moved Γ g) = g.matrix a := by
  choose F hF he using fun i => source_replay (p i)
  refine ⟨fun w => of fun j i => F i w j,fun j i => (hF i).poly j,
    fun w i => (hF i).draw w,fun g => ?_⟩
  ext j i
  simp only [of_apply,(hF i).equiv,he,Change.run_eq,mulVec,dotProduct]
  simp [delta]

def Restored (k : Subfield ℂ) (Γ : Menu) (v : Values Γ) (a : Bundle A)
    (Δ : Menu) (b : Bundle A) :=
  ∀ s, Pull k Γ v (a.side s) Δ (b.side s)

theorem restore_from {Ω : Menu} (h : Alphabet k Γ a) (hv : inOrbitClosure Γ v)
    (hg : (changed Γ v).over k) (t₀ : changed Γ v ⊆ Ω) (hΩ : Ω.over k) :
    ∃ (Δ : Menu) (b : Bundle A), Extends k Ω Δ ∧ Restored k Γ v a Δ b := by
  obtain ⟨J,hj,pj,ej⟩ := pin_basis (a := a) (h.pin true)
  obtain ⟨L,hl,pl,el⟩ := pin_basis (a := a.dual) (h.pin false)
  have he : (L v)ᵀ * J v = 1 := by
    apply (hl.transpose.mul hj).equal (.const _ 1) hv
    rintro _ ⟨g,rfl⟩
    change (L (moved Γ g))ᵀ * J (moved Γ g) = _
    rw [el,ej,g.cancel]
  have ho : Over k (J v) := fun j i => (pj v i).over hg j
  have hu : Over k (L v)ᵀ := fun i j => (pl v i).over hg j
  have : Nonempty A := a.nonempty
  have hw : Has k (changed Γ v) a (J v * (L v)ᵀ) := by
    rw [mul_eq_one_comm.mp he]
    apply Draw.without_change (live_draw (pj v (Classical.arbitrary A))).wires
    intro z
    simp [one_apply]
  obtain ⟨Δ,b,e,t,s⟩ := Extends.image (a := a) hΩ ho hu he (Draw.mono t₀ hw)
  refine ⟨Δ,b,e,?_⟩
  rintro (_|_)
  · refine ⟨List.Subset.trans t₀ e.keep,_,hj.transpose,t.transpose,fun g => ?_⟩
    dsimp only [Bundle.side_f]
    rw [ej,g.dual]
  refine ⟨List.Subset.trans t₀ e.keep,_,hl.transpose,s,fun g => ?_⟩
  dsimp only [Bundle.side_t]
  rw [el,g.cancel]

theorem restore_later {Ω : Menu} (h : Alphabet k Γ a) (hv : inOrbitClosure Γ v)
    (hg : (changed Γ v).over k) (t₀ : Extends k (changed Γ v) Ω) :
    ∃ (Δ : Menu) (b : Bundle A), Extends k Ω Δ ∧ Restored k Γ v a Δ b :=
  restore_from h hv hg t₀.keep t₀.over

theorem restore (h : Alphabet k Γ a) (hv : inOrbitClosure Γ v) (hg : (changed Γ v).over k) :
    ∃ (Δ : Menu) (b : Bundle A), Extends k (changed Γ v) Δ ∧ Restored k Γ v a Δ b :=
  restore_later h hv hg (.start hg)

theorem Restored.alphabet (r : Restored k Γ v a Δ b) (hv : inOrbitClosure Γ v)
    (h : Alphabet k Γ a) : Alphabet k Δ b where
  pin s i := (r s).fixed hv (h.pin s i)
  copy s t u := ((r s).pair ((r t).pair (r u))).fixed hv (h.copy s t u)

end Holant.Replica

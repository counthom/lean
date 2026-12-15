import Holant.Adjoin

/-! # Matrix operations with simultaneous availability -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C} {i : Bundle I}
  {Γ Δ : Menu} {k : Subfield ℂ} {M : Matrix A B ℂ} {N : Matrix B C ℂ}

def Admits (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (b : Bundle B) (M : Matrix A B ℂ) : Prop :=
  Adjoin k Γ (a ⊙ₕ b.dual) (fun z => M z.1 z.2)

theorem HasMap.admits (h : HasMap k Γ a b M) : Admits k Γ a b M := Draw.adjoin h

theorem Adjoin.asMap (h : Adjoin k Γ (a ⊙ₕ b) (fun z => M z.1 z.2)) :
    Admits k Γ a b.dual M := by
  unfold Admits
  rwa [Bundle.dual_dual]

namespace Admits

theorem keep (h : Admits k Γ a b M) (e : Extends k Γ Δ) : Admits k Δ a b M :=
  Adjoin.keep h e

theorem realize (h : Admits k Γ a b M) (hg : Γ.over k) :
    ∃ Δ, Extends k Γ Δ ∧ HasMap k Δ a b M := Adjoin.realize h hg

theorem table (h : Admits k Γ a b M) :
    Adjoin k Γ (a ⊙ₕ b.dual) (fun z => M z.1 z.2) := h

theorem over (h : Admits k Γ a b M) (hg : Γ.over k) : Over k M :=
  fun i j => h.table.over hg (i,j)

theorem mul [Fintype B] (h : Admits k Γ a b M) (g : Admits k Γ b c N) :
    Admits k Γ a c (M * N) := by
  intro Δ r
  obtain ⟨_,s,d⟩ := h r
  obtain ⟨_,t,f⟩ := g (r.trans s)
  exact ⟨_,s.trans t,HasMap.mul (d.keep t) f⟩

theorem transpose (h : Admits k Γ a b M) : Admits k Γ b.dual a.dual Mᵀ := by
  intro Δ r
  obtain ⟨_,s,d⟩ := h r
  exact ⟨_,s,HasMap.transpose d⟩

theorem kron {T : Matrix C I ℂ} (h : Admits k Γ a b M) (g : Admits k Γ c i T) :
    Admits k Γ (a ⊙ₕ c) (b ⊙ₕ i) (M ⊗ₖ T) := by
  intro Δ r
  obtain ⟨_,s,d⟩ := h r
  obtain ⟨_,t,f⟩ := g (r.trans s)
  exact ⟨_,s.trans t,Draw.tensorMap (d.keep t) f⟩

theorem scale (h : Admits k Γ a b M) (z : ℂ) (hz : z ∈ k) : Admits k Γ a b (z • M) := by
  intro Δ r
  obtain ⟨_,s,d⟩ := h r
  exact ⟨_,s,.scale z hz d⟩

theorem flipIn [Fintype B] (h : Admits k Γ a b M) (hb : Alphabet k Γ b) :
    Admits k Γ a b.dual M := by
  have ht : HasMap k Γ b b.dual 1 := by
    unfold HasMap
    rw [Bundle.dual_dual]
    exact (hb.two true true).without_change fun _ => by simp [one_apply,delta]
  simpa only [Matrix.mul_one] using h.mul ht.admits

theorem flipOut [Fintype A] (h : Admits k Γ a b M) (ha : Alphabet k Γ a) :
    Admits k Γ a.dual b M := by
  have ht : HasMap k Γ a.dual a 1 :=
    (ha.two false false).without_change fun _ => by simp [one_apply,delta]
  simpa only [Matrix.one_mul] using ht.admits.mul h

theorem transposed [Fintype A] [Fintype B] (h : Admits k Γ a b M)
    (ha : Alphabet k Γ a) (hb : Alphabet k Γ b) : Admits k Γ b a Mᵀ := by
  simpa only [Bundle.dual_dual] using (h.transpose.flipIn ha.dual).flipOut hb.dual

theorem asTable [Fintype B] (h : Admits k Γ a b M) (hb : Alphabet k Γ b) :
    Adjoin k Γ (a ⊙ₕ b) (fun z => M z.1 z.2) := by
  simpa only [Bundle.dual_dual] using (h.flipIn hb).table

theorem adjoint [Fintype A] [Fintype B] [ConjField k] (h : Admits k Γ a b M)
    (ha : Alphabet k Γ a) (hb : Alphabet k Γ b) : Admits k Γ b a Mᴴ :=
  (h.transposed ha hb).table.conjugate (hb.pair ha.dual)

theorem power [Fintype A] [DecidableEq A] {H G : Sq A} (h : Admits k Γ a a H)
    (hp : PowerPoint H G) (hk : Over k G) : Admits k Γ a a G := by
  intro Δ r
  obtain ⟨_,s,d⟩ := h r
  have e := Extends.power s.over (a := a) d hp hk
  exact ⟨_,s.trans e,Has.named List.mem_cons_self⟩

theorem inverse [Fintype A] [DecidableEq A] {H : Sq A} (h : Admits k Γ a a H)
    (hu : IsUnit H) : Admits k Γ a a H⁻¹ := by
  intro Δ r
  obtain ⟨_,s,d⟩ := h r
  have e := Extends.inv s.over (a := a) d hu
  exact ⟨_,s.trans e,Has.named List.mem_cons_self⟩

end Admits

theorem NoQ.copied_triangle [IsAlgClosed k] [ConjField k]
    [Fintype A] [Fintype B] [Fintype C]
    (hq : NoQ k Γ) (hg : Γ.over k) (ha : Alphabet k Γ a)
    (hb : Alphabet k Γ b) (hc : Alphabet k Γ c)
    {F : Matrix (A × B) C ℂ} (h : Admits k Γ (a ⊙ₕ b) c F) : Triangle F := by
  have hd := (ha.pair hb).pair hc.dual
  have e := (h.table.conjugate hd).reverse hd
  obtain ⟨Δ,r,d,f⟩ := h.table.together e hg
  exact (noQ_iff_threeGroups.mp hq) r.reach a b c.dual F d f

end Holant

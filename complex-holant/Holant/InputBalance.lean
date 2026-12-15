import Holant.SlotGram

/-! # Equality of the two slot marginals, with a transpose -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}

variable (c : Closed G)

def read {T : E → Type} (c : Closed G) (f : ∀ p : Addr G, T (atEdge G p).1) :
    ∀ z : E × Bool, T z.1 :=
  Equiv.piCongrLeft (fun z : E × Bool => T z.1) (Equiv.ofBijective (atEdge G) c) f

omit [Fintype E] [Fintype X] in
theorem read_at {T : E → Type} (f : ∀ p : Addr G, T (atEdge G p).1) (p : Addr G) :
    read c f (atEdge G p) = f p := Equiv.piCongrLeft_apply_apply _ _ _ _

def marginal (c : Closed G) (x : State W G) :=
  read (T := fun e => Sq (W e).ι) c (fun p => slotGram (tensor x p.1) p.2)

theorem marginal_at (x : State W G) (i : X) (j : (G i).I) :
    marginal c x ((G i).edge j,(G i).sign j) = slotGram (tensor x i) j :=
  read_at c _ ⟨i,j⟩

theorem total_at (x : State W G) (M : ArrayM) :
    total (catalogue x) M = ∑ e, (localSum M (tag W e) *
      (marginal c x (e,true) - (marginal c x (e,false))ᵀ)).trace := by
  let f (z : E × Bool) :=
    (localSum M ((tag W z.1).side z.2) * marginal c x z).trace
  have he : total (catalogue x) M = ∑ z, f z := by
    rw [catalogue,named,total_listed,← (Equiv.ofBijective _ c).sum_comp f,
      Fintype.sum_sigma,Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ _ : Unit, moment M (tab (panelAt W G i).slots (x ⟨i,()⟩))) = _
    rw [Fintype.sum_unique]
    erw [(panelAt W G i).moment_eq M (x ⟨i,()⟩)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (localSum M (site W G i j) *
      marginal c x ((G i).edge j,(G i).sign j)).trace
    rw [marginal_at]
    rfl
  rw [he,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [f,Bundle.side_t,Bundle.side_f,dual_local,Matrix.neg_mul,
    Matrix.trace_neg,Matrix.mul_sub,Matrix.trace_sub]
  rw [sub_eq_add_neg]
  congr 2
  rw [← trace_transpose,transpose_mul,transpose_transpose,trace_mul_comm]

theorem balance_iff (x : State W G) :
    Balanced x ↔ ∀ e, marginal c x (e,true) = (marginal c x (e,false))ᵀ := by
  rw [Balanced,balanced_iff]
  constructor
  · intro h e
    ext i j
    let T := Function.update (fun a => (0 : Sq (W a).ι)) e (single j i 1)
    obtain ⟨M,he⟩ := assign_test (W := localType (edges W)) (fun p => T p.1)
    have g (a) : localSum M (tag W a) = T a := he ⟨a,()⟩
    have u := h M
    rw [total_at c,Finset.sum_eq_single e] at u
    · simpa [g,T,trace_single_mul,sub_eq_zero] using u
    · intro a _ ha
      rw [g,show T a = 0 from Function.update_of_ne ha _ _,Matrix.zero_mul,trace_zero]
    · simp
  intro h M
  rw [total_at c]
  simp [h]

end Holant.Layout.Compression

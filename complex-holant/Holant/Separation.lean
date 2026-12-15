import Holant.SpanCalculus
import Holant.Split

/-!
# Physical tests on a balanced list

An arbitrary normalized exposed family in the same list has a
semisimple generated algebra and admits a legal simultaneous split.
The proof of separation uses a linear combination only as a witness to
the existence of a single tester.
-/

open Matrix
open scoped ComplexOrder
noncomputable section
namespace Holant.Replica
open Classical Measurement

variable {A I : Type} [Fintype A] {a : Bundle A} {i : Bundle I}
  {Γ : Menu} {k : Subfield ℂ} {X Y : Sq A}

def operators (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : Submodule ℂ (Sq A) :=
  (Space k Γ (ends a)).comap ({
    toFun := flat
    map_add' _ _ := rfl
    map_smul' _ _ := rfl } : Sq A →ₗ[ℂ] (A × A → ℂ))

omit [Fintype A] in
theorem op_mem (h : Has k Γ a X) : X ∈ operators k Γ a := mem_space h

theorem op_mul (hx : X ∈ operators k Γ a) (hy : Y ∈ operators k Γ a) :
    X * Y ∈ operators k Γ a :=
  Space.join (a := a) (i := a) (b := a.dual)
    (u := fun z => X z.1 z.2) (v := fun z => Y z.1 z.2) hx hy

omit [Fintype A] in
theorem BalancedList.op_adj (h : BalancedList Γ) (hx : X ∈ operators k Γ a) :
    Xᴴ ∈ operators k Γ a := by
  have hh := h.star (k := k) (a := ends a) (x := fun z => X z.1 z.2) hx
  simp only [ends,Bundle.dual_pair,Bundle.dual_dual] at hh
  exact Space.perm (.comm _ _) hh

theorem tester_zero (h : ∀ T, Has k Γ a T → (T * X).trace = 0)
    (hy : Y ∈ operators k Γ a) : (Y * X).trace = 0 := by
  have hh : (fun z => Y z.1 z.2) ∈ Space k Γ (ends a) := hy
  let mat (v : A × A → ℂ) := Matrix.of fun i j => v (i,j)
  suffices ∀ v ∈ Space k Γ (ends a), (mat v * X).trace = 0 from this (fun z => Y z.1 z.2) hh
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv => exact h (mat v) hv
  | zero => change ((0 : Sq A) * X).trace = 0; simp
  | add v w _ _ hv hw =>
    change ((mat v + mat w) * X).trace = 0
    rw [Matrix.add_mul,trace_add,hv,hw,add_zero]
  | smul z v _ hv =>
    change ((z • mat v) * X).trace = 0
    rw [Matrix.smul_mul,trace_smul,hv,smul_zero]

theorem BalancedList.separate (h : BalancedList Γ) (hx : X ∈ operators k Γ a)
    (he : ∀ T, Has k Γ a T → (T * X).trace = 0) : X = 0 :=
  trace_conjTranspose_mul_self_eq_zero_iff.mp (tester_zero he (h.op_adj hx))

variable [DecidableEq A] {F : I → Sq A}

theorem op_adjoin (hf : ∀ j, Has k Γ a (F j)) (hn : Normalized F) :
    (Algebra.adjoin ℂ (Set.range F)).toSubmodule ≤ operators k Γ a := by
  have h₀ : Submodule.span ℂ (Set.range F) ≤ operators k Γ a := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact op_mem (hf j)
  intro x hx
  change x ∈ Algebra.adjoin ℂ (Set.range F) at hx
  induction hx using Algebra.adjoin_induction with
  | mem _ hx => exact h₀ (Submodule.subset_span hx)
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact (operators k Γ a).smul_mem _ (h₀ hn)
  | add _ _ _ _ hy hz => exact (operators k Γ a).add_mem hy hz
  | mul _ _ _ _ hy hz => exact op_mul hy hz

theorem BalancedList.separates (h : BalancedList Γ) (hf : ∀ j, Has k Γ a (F j))
    (hn : Normalized F) :
    Separates (Algebra.adjoin ℂ (Set.range F)) {T | Has k Γ a T} :=
  fun _ hx => h.separate (op_adjoin hf hn hx)

theorem BalancedList.split [IsAlgClosed k] [ConjField k] [Fintype I] (h : BalancedList Γ)
    (hg : Γ.over k) (hq : NoQ k Γ) (hi : Alphabet k Γ i)
    (hf : Exposed k Γ i a F) (hn : Normalized F) :
    ∃ d : MatrixSystem (Algebra.adjoin ℂ (Set.range F)), Nonempty (Split k Γ a d) :=
  hf.split hg hi hq hn (h.separates (hf.pin (hi.copies hg)) hn)

end Holant.Replica

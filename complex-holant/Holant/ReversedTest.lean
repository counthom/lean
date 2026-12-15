import Holant.ReversedOrbit
import Holant.ResidualProducts

/-!
# Necessity of (R) on the joint diagram cones

The sole rank hypothesis concerns actual diagrams with actual classical
labels in extensions of the starting menu. Neither free adjoints nor
a fixed alphabet basis is required there.
-/

open Matrix
noncomputable section
namespace Holant.Reversed
open Replica Jets Residual

variable {A B D α : Type} {V : α → Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {d : Bundle D} {c : Cuts D V}
  [Fintype A] [DecidableEq A] [Fintype D] [Fintype B] [DecidableEq B]
  [Fintype α] [DecidableEq α] [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)]
  [∀ t, Nonempty (V t)] {J : Matrix A B ℂ} {L : Matrix B A ℂ}

def extended (L : Matrix B A ℂ) (F : B → Blocks V) (i : A) : Blocks V :=
  fun t => readLabel L (fun j => F j t) i

def Encoded (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (d : Bundle D) (c : Cuts D V)
    (J : Matrix A B ℂ) (L : Matrix B A ℂ) (F G : B → Blocks V) :=
  Limit k Γ a d c (J*L) (Pattern.change J L (Pattern.tensor (Multiplication.copy B ℂ)))
    (Pattern.cupChange J 1) (extended L F) (extended L G)

omit [DecidableEq A] [Fintype α] [DecidableEq α] [∀ t, DecidableEq (V t)]
    [∀ t, Nonempty (V t)] in
theorem test_extended (e : L*J = 1) (F G : B → Blocks V) :
    test J (extended L F) (extended L G) = Residual.products F G := by
  have he (H : B → Blocks V) (i : B) (t : α) :
      readLabel J (fun j => extended L H j t) i = H i t := by
    change readLabel J (readLabel L (fun j => H j t)) i = _
    rw [← read_mul,e]
    simp [readLabel,one_apply,ite_smul]
  funext p t
  rw [test,he,he]
  rfl

variable [IsAlgClosed k] [ConjField k] [Nonempty B]

theorem Bound.good (hr : Bound k Γ d c B) (hq : NoQ k Γ) (hg : Γ.over k)
    {v : Pattern.Decor A B (Fields A V) → ℂ}
    (hv : v ∈ Pattern.good (source k Γ a d c) B) :
    Controls same (test (Pattern.inj v) (visible true (Pattern.aux v))
      (visible false (Pattern.aux v))) := by
  obtain ⟨e,w,C,hu,⟨hs,hx⟩,ht,hp,hm,hc⟩ := hv
  obtain ⟨x,hf⟩ := hx true
  obtain ⟨y,hg'⟩ := hx false
  let f := basis false w
  let g := basis true w
  let E := Pattern.inj v
  let R := Pattern.ret v
  have he : R * g * (f * E) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc g,show g*f = 1 from mul_eq_one_comm.mp ht,
      Matrix.one_mul]
    exact e
  have hP : ConeMap k Γ a a (f * E * (R*g)) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc f E]
    exact hp
  rw [Pattern.change_comp] at hm
  rw [Pattern.cup_comp] at hc
  exact presented hs hf hg' E (hr.encoded hq hg he hP hm hc hu x y)

omit [DecidableEq α] [∀ t, Nonempty (V t)] [IsAlgClosed k] [ConjField k] [Nonempty B] in
theorem Limit.lift (e : L*J = 1) {F G : A → Blocks V}
    (hx : Limit k Γ a d c (J*L)
      (Pattern.change J L (Pattern.tensor (Multiplication.copy B ℂ)))
      (Pattern.cupChange J 1) F G) :
    Pattern.decorate J L (fields F G) ∈ Holant.zClosure id (Pattern.good (source k Γ a d c) B) :=
  Pattern.Laws.lift (D := source k Γ a d c) (x := fields F G) source_laws e hx

def recovered (v : Pattern.Decor A B (Fields A V) → ℂ) :=
  test (Pattern.inj v) (visible true (Pattern.aux v)) (visible false (Pattern.aux v))

omit [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype α] [DecidableEq α]
    [∀ t, Nonempty (V t)] [∀ t, DecidableEq (V t)] [Nonempty B] in
theorem recovered_eq (F G : A → Blocks V) :
    recovered (Pattern.decorate J L (fields F G)) = test J F G := by
  have ht : visible true (fields F G) = F := rfl
  have hf : visible false (fields F G) = G := rfl
  change test J (visible true (fields F G)) (visible false (fields F G)) = _
  rw [ht,hf]

omit [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype α] [DecidableEq α]
    [∀ t, Nonempty (V t)] [∀ t, DecidableEq (V t)] [Nonempty B] in
theorem poly_recovered : ∀ p, PolyFn id (fun v : Pattern.Decor A B (Fields A V) → ℂ =>
    familyEntries (recovered v) p) := by
  let u := (id : (Pattern.Decor A B (Fields A V) → ℂ) → _)
  have j : PolyMatrix u Pattern.inj := fun i r => PolyFn.var u (.inl (i,r))
  have pf (b : Bool) (i : A) (t : α) :
      PolyMatrix u (fun v => visible b (Pattern.aux v) i t) :=
    fun r s => PolyFn.var u (.inr (.inr (b,i,⟨t,r,s⟩)))
  exact poly_test j (pf true) (pf false)

theorem Bound.limit (hr : Bound k Γ d c B) (hq : NoQ k Γ) (hg : Γ.over k)
    (e : L*J = 1) {F G : A → Blocks V}
    (hx : Limit k Γ a d c (J*L)
      (Pattern.change J L (Pattern.tensor (Multiplication.copy B ℂ)))
      (Pattern.cupChange J 1) F G) :
    Controls same (test J F G) := by
  rw [← recovered_eq (L := L)]
  exact controls_map (F := recovered) poly_recovered (hx.lift e) (fun _ hv => hr.good hq hg hv)

theorem Bound.controls (hr : Bound k Γ d c B) (hq : NoQ k Γ) (hg : Γ.over k)
    (e : L*J = 1) {F G : B → Blocks V} (hx : Encoded k Γ a d c J L F G) :
    Controls diagonalLabels (Residual.products F G) := by
  have ht := hr.limit hq hg e (F := extended L F) (G := extended L G) hx
  rw [test_extended e] at ht
  exact ht

theorem Bound.reversed (hr : Bound k Γ d c B) (hq : NoQ k Γ) (hg : Γ.over k)
    (e : L*J = 1) {F G : B → Blocks V} (hx : Encoded k Γ a d c J L F G) :
    ReversedTest F G := (hr.controls hq hg e hx).reversedTest

theorem Bound.proportional (hr : Bound k Γ d c B) (hq : NoQ k Γ) (hg : Γ.over k)
    (e : L*J = 1) {F : B → Blocks V} (hx : Encoded k Γ a d c J L F (adjoints F))
    (hf : GlobalRanges F) (t : α) {i : B} (hi : F i t ≠ 0) :
    IsUnit (F i t) ∧ ∀ j, ∃ z : ℂ, F j t = z • F i t :=
  (hr.reversed hq hg e hx).proportional hf t hi

end Holant.Reversed

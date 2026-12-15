import Holant.Projection

/-!
# Decomposing the identity into minimal projections

We first split projections in the paired algebra that commute with P.
A non-scalar Hermitian element splits its corner by a spectral cut.
The next step removes the commutation condition.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} [Fintype A] [Fintype B]
  {F : I → Matrix B A ℂ} {X X' P p q : Sq A} {Y Q : Sq B}

/-- The first coordinate of the paired algebra. -/
def Linked (F : I → Matrix B A ℂ) (X : Sq A) : Prop := ∃ Y, Paired F X Y

namespace Linked

theorem zero : Linked F 0 := ⟨_, .zero⟩
theorem one [DecidableEq A] [DecidableEq B] : Linked F 1 := ⟨_, .one⟩
theorem add (h : Linked F X) (g : Linked F X') : Linked F (X + X') :=
  ⟨_, h.choose_spec.add g.choose_spec⟩
theorem sub (h : Linked F X) (g : Linked F X') : Linked F (X - X') :=
  ⟨_, h.choose_spec.sub g.choose_spec⟩
theorem mul (h : Linked F X) (g : Linked F X') : Linked F (X * X') :=
  ⟨_, h.choose_spec.mul g.choose_spec⟩
theorem smul (h : Linked F X) (c : ℂ) : Linked F (c • X) := ⟨_, h.choose_spec.smul c⟩
theorem adj (h : Linked F X) : Linked F Xᴴ := ⟨_, h.choose_spec.adj⟩

end Linked

variable [Fintype I]

theorem Balanced.adj_image (h : Balanced F P Q) (g : Paired F X Y) (hx : X.IsHermitian) :
    Y.IsHermitian := by
  have he := g.adj
  rw [hx.eq] at he
  exact h.unique he g

theorem Balanced.proj_image (h : Balanced F P Q) (g : Paired F X Y) (hx : OrthProj X) :
    OrthProj Y := by
  have he := g.mul g
  rw [hx.idem] at he
  exact ⟨h.adj_image g hx.herm, h.unique he g⟩

omit [Fintype I] in
theorem Paired.cut_pair [DecidableEq A] [DecidableEq B] (h : Paired F X Y)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (t : ℝ) :
    Paired F (cut hx t) (cut hy t) := by
  constructor
  · intro i
    exact (spectral_intertwine hx hy (fun z => if z = t then 1 else 0) (h.forward i).symm).symm
  · intro i
    exact (spectral_intertwine hy hx (fun z => if z = t then 1 else 0) (h.backward i).symm).symm

/-- At first minimality is required only inside the commutant of P. -/
structure Atom (F : I → Matrix B A ℂ) (P p : Sq A) : Prop where
  proj : OrthProj p
  ne : p ≠ 0
  linked : Linked F p
  comm : P * p = p * P
  minimal : ∀ X : Sq A, X.IsHermitian → Linked F X → P * X = X * P → p * X = X →
    ∃ c : ℂ, X = c • p

omit [Fintype I] in
/-- The noncommuting case will be deduced from this lemma using positivity. -/
theorem Atom.scalar_commuting (hp : Atom F P p) (hP : P.IsHermitian)
    (hx : Linked F X) (hc : P * X = X * P) (hl : p * X = X) (hr : X * p = X) :
    ∃ c : ℂ, X = c • p := by
  have ha : P * Xᴴ = Xᴴ * P := by
    simpa only [conjTranspose_mul, hP.eq] using congrArg Matrix.conjTranspose hc.symm
  have hb : p * Xᴴ = Xᴴ := by
    simpa only [conjTranspose_mul, hp.proj.herm.eq] using congrArg Matrix.conjTranspose hr
  obtain ⟨a,ea⟩ := hp.minimal (X + Xᴴ)
    (by show (X + Xᴴ)ᴴ = _; simp [add_comm]) (hx.add hx.adj)
    (by rw [Matrix.mul_add, Matrix.add_mul, hc, ha]) (by rw [Matrix.mul_add, hl, hb])
  obtain ⟨b,eb⟩ := hp.minimal (Complex.I • (X - Xᴴ))
    (by
      show (Complex.I • (X - Xᴴ))ᴴ = _
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def,
        Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
    ((hx.sub hx.adj).smul _)
    (by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hc, ha])
    (by rw [Matrix.mul_smul, Matrix.mul_sub, hl, hb])
  refine ⟨(a - Complex.I * b) / 2, ?_⟩
  ext i j
  have e := congrArg (fun M => M i j) ea
  have g := congrArg (fun M => M i j) eb
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e g ⊢
  linear_combination (1/2 : ℂ) * e - (Complex.I/2) * g +
    ((X i j - Xᴴ i j)/2) * Complex.I_sq

namespace Balanced
variable (h : Balanced F P Q)
include h

theorem find_atom (p : Sq A) (hp : OrthProj p) (hne : p ≠ 0)
    (hl : Linked F p) (hc : P * p = p * P) :
    ∃ q, Atom F P q ∧ p * q = q := by
  by_cases hm : ∀ X : Sq A, X.IsHermitian → Linked F X → P * X = X * P → p * X = X →
      ∃ c : ℂ, X = c • p
  · exact ⟨p, ⟨hp,hne,hl,hc,hm⟩, hp.idem⟩
  push Not at hm
  obtain ⟨X,hx,⟨Y,hy⟩,hcx,hpx,hns⟩ := hm
  have hn : X ≠ 0 := fun h0 => hns 0 (h0.trans (zero_smul _ p).symm)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt hx.eigenvalues_eq_zero_iff.mp hn)
  let t := hx.eigenvalues i
  have ht : t ≠ 0 := hi
  let e := cut hx t
  have he : OrthProj e := cut_proj hx t
  have hnz : e ≠ 0 := cut_ne_zero hx i
  have hle : Linked F e := ⟨_, hy.cut_pair hx (h.adj_image hy hx) t⟩
  have hce : P * e = e * P :=
    (spectral_intertwine hx hx (fun z => if z = t then 1 else 0) hcx.symm).symm
  have hpe : p * e = e := cut_under hx ht hpx
  have hneq : e ≠ p := by
    intro heq
    have hr : X * p = X := by
      simpa only [conjTranspose_mul, hx.eq, hp.herm.eq] using congrArg Matrix.conjTranspose hpx
    exact hns t (by rw [← hr, ← heq, cut_eigen])
  have hd := hp.rank_lt he hpe hneq
  obtain ⟨q,hq,heq⟩ := find_atom e he hnz hle hce
  exact ⟨q,hq,under_trans hpe heq⟩
termination_by p.rank

theorem split (p : Sq A) (hp : OrthProj p) (hl : Linked F p) (hc : P * p = p * P) :
    ∃ (J : Type) (_ : Fintype J) (e : J → Sq A),
      (∀ j, Atom F P (e j)) ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ j, p * e j = e j) ∧ (∑ j, e j) = p := by
  by_cases hz : p = 0
  · exact ⟨Empty,inferInstance,fun _ => 0,by simp [hz]⟩
  obtain ⟨q,hq,hpq⟩ := h.find_atom p hp hz hl hc
  have hr := hp.sub hq.proj hpq
  have hpr : p * (p-q) = p-q := by rw [Matrix.mul_sub, hp.idem, hpq]
  have hne : p - q ≠ p := fun e => hq.ne (by simpa using e)
  have hd := hp.rank_lt hr hpr hne
  have hcr : P * (p-q) = (p-q) * P := by rw [Matrix.mul_sub, Matrix.sub_mul, hc, hq.comm]
  obtain ⟨J,_,e,he,ho,hrj,hs⟩ := split (p-q) hr (hl.sub hq.linked) hcr
  have hqe (j) : q * e j = 0 := by
    have hz' : q * (p-q) = 0 := by
      rw [Matrix.mul_sub, hp.reverse hq.proj hpq, hq.proj.idem, sub_self]
    rw [← hrj j, ← Matrix.mul_assoc, hz', Matrix.zero_mul]
  refine ⟨Option J, inferInstance, fun t => t.elim q e, ?_, ?_, ?_, ?_⟩
  · rintro (_|j)
    · exact hq
    · exact he j
  · rintro (_|i) (_|j) hn
    · exact (hn rfl).elim
    · exact hqe j
    · exact hq.proj.orth (he i).proj (hqe i)
    · exact ho _ _ (fun hij => hn (congrArg some hij))
  · rintro (_|j)
    · exact hpq
    · exact under_trans hpr (hrj j)
  · simp [Fintype.sum_option, hs]
termination_by p.rank

theorem atoms [DecidableEq A] :
    ∃ (J : Type) (_ : Fintype J) (e : J → Sq A),
      (∀ j, Atom F P (e j)) ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧ (∑ j, e j) = 1 := by
  obtain ⟨J,_,e,he,ho,_,hs⟩ := h.split 1 .one .one (by simp)
  exact ⟨J, inferInstance, e, he, ho, hs⟩

end Balanced
end Holant

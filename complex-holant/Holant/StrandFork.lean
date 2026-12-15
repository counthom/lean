import Holant.StrandConverters

/-! # The two signed conversions for a fork, and the unchanged case -/

open Matrix
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual Reversed Tower Network

variable {E X : Type} {W : E → Port}
open Measurement

variable {p q r : Port} {k : Subfield ℂ} {Γ : Menu}
open scoped Kronecker
open Compression

abbrev single (p : Port) : Factors where
  K := Unit
  S := Unit
  part _ := p
  V _ _ := p.ι
  localCuts _ :=
    let s := oneSector p
    ⟨s.P,s.c,s.laws,s.total⟩
  repeated := Or.inl inferInstance

def unchanged (p : Port) : Realization p (single p) p.wire where
  place := ⟨fun x => x (),fun i _ => i,fun x => by funext j; cases j; rfl,fun _ => rfl⟩
  law b _ x := by rw [Fintype.sum_unique]; rfl
  P _ := 1
  coord _ := by ext x y; rw [Factors.mark,across,of_apply,Fintype.prod_unique]; rfl
  L := 1
  B := 1
  retract := Matrix.one_mul _
  image := by rw [Fintype.sum_unique,Matrix.one_mul]

theorem unchanged_legal (h : Has k Γ p.wire 1) : (unchanged p).map.system.Legal k Γ :=
  (unchanged p).legal ⟨Bundle.empty,Alphabet.empty,Exposed.constant h⟩ h h

variable {S : Type} [Fintype S] [Nonempty S]

structure Part (p : Port) (S : Type) [Fintype S] where
  V : S → Type
  [fv : ∀ s, Fintype (V s)]
  [dv : ∀ s, DecidableEq (V s)]
  [nv : ∀ s, Nonempty (V s)]
  data : Decomposition p.ι V

attribute [instance] Part.fv Part.dv Part.nv

omit [Nonempty S] in
theorem part_exists {P : S → Sq p.ι} (h : Partition P) :
    ∃ c : Part p S, c.data.P = P := by
  choose J R f e using fun i => split_projection (h.sep.idem i)
  have vn (i : S) : Nonempty (Fin (P i).rank) := by
    by_contra! a
    apply h.ne i
    rw [← f i]
    ext u v
    simp [mul_apply]
  have hx : CutBasis P (⟨J,R⟩ : Cuts p.ι (fun i => Fin (P i).rank)) :=
    ⟨e,f,fun i j a => by simpa [a] using h.sep i j⟩
  exact ⟨⟨_,P,⟨J,R⟩,hx,h.total⟩,rfl⟩

abbrev two (q r : Port) : Bool → Port
  | true => q
  | false => r

abbrev binary (u : Part q S) (v : Part r S) : Factors where
  K := Bool
  S := S
  part := two q r
  V := Bool.rec v.V u.V
  fv := by intro b; cases b; exact v.fv; exact u.fv
  dv := by intro b; cases b; exact v.dv; exact u.dv
  nv := by intro b; cases b; exact v.nv; exact u.nv
  localCuts := by intro b; cases b; exact v.data; exact u.data
  repeated := Or.inr inferInstance

variable (a : Fork k Γ p q r) (u : Part q a.I) (v : Part r a.I)

abbrev binaryPlace : (binary u v).A ≃ q.ι × r.ι where
  toFun x := (x true,x false)
  invFun y := fun b => by cases b; exact y.2; exact y.1
  left_inv x := by funext b; cases b <;> rfl
  right_inv _ := rfl

def realizeFork (e : u.data.P = a.P) (h : v.data.P = a.Q) :
    Realization p (binary u v) (q.wire ⊙ₕ r.wire) where
  place := binaryPlace a u v
  law b _ x := by rw [Bundle.side_pair,Fintype.sum_bool]; rfl
  P := a.mark
  coord s := by
    ext x y
    change a.P s (x true) (y true) * a.Q s (x false) (y false) = _
    rw [← e,← h]
    rw [Factors.mark,across,of_apply,Fintype.prod_bool]
  L := a.J
  B := a.R
  retract := a.retract
  image := a.image

include a in
theorem fork_exists (hg : Γ.over k) : ∃ T : System p, T.Legal k Γ ∧
    (∀ i, T.part i = q ∨ T.part i = r) ∧ Fintype.card T.K = 2 := by
  obtain ⟨u,e⟩ := part_exists (p := q) a.first
  obtain ⟨v,h⟩ := part_exists (p := r) a.second
  refine ⟨(realizeFork a u v e h).map.system,?_,?_,Fintype.card_bool⟩
  · exact (realizeFork a u v e h).legal
      ⟨a.i,a.alpha,a.left.tensor a.right (a.alpha.copies hg)⟩ a.unpack a.pack
  intro b
  cases b
  · exact Or.inr rfl
  exact Or.inl rfl

end Holant.Layout.Strand

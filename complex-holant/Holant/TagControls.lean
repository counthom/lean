import Holant.TagPresent
import Holant.TargetPair

/-!
# Transferring both residual controls to a tagged limit
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical Reversed Jets Tower

variable {A B D I : Type} {V : I → Type} {a : Bundle A} {d : Bundle D}
    {k k' : Subfield ℂ} {Γ Λ : Menu} {p : TagMap} {v : Values Λ}
    [Fintype A] [DecidableEq A] [Fintype D]
    [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)]
    {c : Cuts D V} {E : ∀ t, Matrix D (V t) ℂ}
    {P C : Sq A} {M : Pattern.ProductMap A} {F G : A → Sq D}

namespace TagLimit
variable (h : TagLimit k Γ p Λ v (AlignedCuts d c E))

include h in
theorem reversed (hp : ConeMap k' (changed Λ v) a a P)
    (hm : ConeMap k' (changed Λ v) a (a ⊙ₕ a) M)
    (hc : ConeMap k' (changed Λ v) a a.dual C)
    (hf : ConeFamily k' (changed Λ v) a.dual d F)
    (hg : ConeFamily k' (changed Λ v) a.dual d G) :
    Limit k Γ (p.lower a) (p.lower d) c P M C (blocksOf E F) (blocksOf E G) := by
  have b := hp.sample.pair (hm.sample.pair (hc.sample.pair (hf.sample.pair hg.sample)))
  refine b.visit h (observe E) (poly_observe E) ?_
  rintro _ ⟨g,m,r⟩ _ ⟨u,i,l,x,y⟩
  exact m.present r u i l x y

variable [Fintype B] [DecidableEq B] {J : Matrix A B ℂ} {L : Matrix B A ℂ}

omit [Fintype A] [DecidableEq A] [DecidableEq B] [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)] in
theorem read_blocks (E : ∀ t, Matrix D (V t) ℂ) (L : Matrix B A ℂ) (F : B → Sq D) :
    extended L (blocksOf E F) = blocksOf E (readLabel L F) := by
  funext i t
  simp only [extended,blocksOf,restrictGate,readLabel,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]

include h in
theorem encoded {X Y : B → Sq D} (l : LabelCode k' (changed Λ v) a J L)
    (f : Coded k' (changed Λ v) a L d X) (g : Coded k' (changed Λ v) a L d Y) :
    Encoded k Γ (p.lower a) (p.lower d) c J L (blocksOf E X) (blocksOf E Y) := by
  rw [Encoded,read_blocks,read_blocks]
  exact h.reversed l.proj l.copy l.cup f g

variable [DecidableEq D] [∀ t, Nonempty (V t)] {Q : I → Sq D}
include h

theorem controls (q : AllReversed k Γ (p.lower d) Q) (e : CutBasis Q c)
    (s : StableCones k' (changed Λ v)) : ControlTest k' (changed Λ v) d E :=
  q.controls e s (fun a _ _ _ _ l f g => ⟨p.lower a,h.encoded l f g⟩)

theorem slot [IsAlgClosed k] [ConjField k] (hq : NoQ k Γ) (hg : Γ.over k)
    (q : AllReversed k Γ (p.lower d) Q)
    (t : AllReversed k Γ (p.lower d ⊙ₕ p.lower d) (double Q)) (e : CutBasis Q c)
    (s : StableCones k' (changed Λ v)) (f : ∀ i, Frame (E i)) :
    SlotControl k' (changed Λ v) d E where
  stable := s
  first := h.square hq hg _
  second := h.square hq hg _
  one := h.controls q e s
  two := (h.weaken (fun _ r => r.twice)).controls t (twice_basis e) s
  frame := f

end TagLimit
end Holant.Replica

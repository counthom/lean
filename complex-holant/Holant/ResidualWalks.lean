import Holant.ResidualTransport
import Holant.ResidualCirculation

/-!
# Comparing arbitrary walks along a projected route

Every edge occurrence brings a fresh group of unused slots. Evaluation
keeps the two endpoint spaces separate, even when the states agree.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {S E X : Type}

theorem Walk.projected {src dst : E → S} (phase : S → X) (advance : X → X)
    (step : ∀ e, phase (dst e) = advance (phase (src e)))
    {s t u v : S} {es fs : List E} (h : Walk src dst s t es) (k : Walk src dst u v fs)
    (ha : phase s = phase u) (he : es.length = fs.length) :
    es.map (phase ∘ src) = fs.map (phase ∘ src) := by
  induction h generalizing u v fs with
  | nil => cases k <;> simp_all
  | cons e _ ih =>
    cases k with
    | nil => simp at he
    | cons f h =>
      have hh := ih h (by rw [step, step, ha]) (Nat.succ.inj he)
      exact congrArg₂ List.cons ha hh

namespace Chain
variable {A B C D F G : Type}

/-- An aggregate tensor and its travelling matrix. -/
structure Segment (A B D F : Type) where
  W : Type
  finite : Fintype W
  tensor : Matrix (A × B) W ℂ
  matrix : Matrix D F ℂ

attribute [instance] Segment.finite

namespace Segment

def identity (A D : Type) [DecidableEq A] [DecidableEq D] : Segment A A D D where
  W := Unit
  finite := inferInstance
  tensor := of fun p _ => (1 : Sq A) p.1 p.2
  matrix := 1

def product [Fintype B] [Fintype F] (p : Segment A B D F) (q : Segment B C F G) :
    Segment A C D G where
  W := p.W × q.W
  finite := inferInstance
  tensor := link p.tensor q.tensor
  matrix := p.matrix * q.matrix

variable [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]

theorem trivial (T : TraceEmbedding D A) :
    Transport (identity A D).tensor T T (identity A D).matrix := by
  have he (w : Unit) : panel (identity A D).tensor w = 1 := rfl
  have hf (w : Unit) : panel (flip (identity A D).tensor) w = 1 :=
    transpose_one
  refine ⟨?_, ?_, ⟨1, Matrix.one_mul _, Matrix.one_mul _⟩, ?_⟩
  · exact full_of_cancel fun X Y h => by simpa only [he, Matrix.mul_one] using h ()
  · exact full_of_cancel fun X Y h => by simpa only [hf, Matrix.mul_one] using h ()
  · intro X Y h w
    change X * 1 = 1 * Y at h
    rw [Matrix.one_mul, Matrix.mul_one] at h
    change T.repr X * 1 = 1 * T.repr Y
    rw [Matrix.one_mul, Matrix.mul_one, h]

end Segment

/-- State indices may carry different physical and travelling spaces.
A phase is a position on the projected route, before specifying a sector. -/
structure System (S E X : Type) where
  src : E → S
  dst : E → S
  phase : S → X
  advance : X → X
  step : ∀ e, phase (dst e) = advance (phase (src e))
  V : S → Type
  D : S → Type
  spaces : ∀ s, Fintype (V s)
  factors : ∀ s, Fintype (D s)
  physical : ∀ s, Nonempty (V s)
  travelling : ∀ s, Nonempty (D s)
  site : ∀ s, TraceEmbedding (D s) (V s)
  word : ∀ e, Segment (V (dst e)) (V (src e)) (D (dst e)) (D (src e))

attribute [instance] System.spaces System.factors System.physical System.travelling

namespace System
variable (d : System S E X)

abbrev Open (s t : S) := Segment (d.V t) (d.V s) (d.D t) (d.D s)

inductive Evaluates : ∀ {s t : S}, List E → d.Open s t → Prop where
  | nil (s : S) : Evaluates [] (Segment.identity (d.V s) (d.D s))
  | cons (e : E) {t : S} {es : List E} {p : d.Open (d.dst e) t} :
      Evaluates es p → Evaluates (e :: es) (p.product (d.word e))

def Local : Prop :=
  ∀ e, Transport (d.word e).tensor (d.site (d.dst e)) (d.site (d.src e)) (d.word e).matrix

/-- The test applies within one family on the same projected chain,
prior to any further equality constraints on its word labels. -/
def Tested : Prop :=
  ∀ {s t : S} {es fs : List E} {p q : d.Open s t},
    d.Evaluates es p → d.Evaluates fs q → es ≠ [] →
    es.map (d.phase ∘ d.src) = fs.map (d.phase ∘ d.src) →
    OrdinaryTest (p.tensor * p.tensorᴴ) ∧
      Crossed (p.tensor * p.tensorᴴ) (q.tensor * q.tensorᴴ)

variable {d} {s t : S} {es fs : List E} {p q : d.Open s t}

theorem evaluation (h : Walk d.src d.dst s t es) : ∃ p : d.Open s t, d.Evaluates es p := by
  induction h with
  | nil => exact ⟨_, .nil _⟩
  | cons e _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨_, .cons e hp⟩

theorem Evaluates.walk (h : d.Evaluates es p) : Walk d.src d.dst s t es := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

theorem Evaluates.carries (h : d.Evaluates es p) (hd : d.Local) :
    Transport p.tensor (d.site t) (d.site s) p.matrix := by
  induction h with
  | nil => exact Segment.trivial _
  | cons e _ ih => exact ih.compose (hd e)

theorem Evaluates.compare (h : d.Evaluates es p) (g : d.Evaluates fs q)
    (hd : d.Local) (ht : d.Tested) (he : es.length = fs.length) :
    ∃ c : ℂ, c ≠ 0 ∧ q.matrix = c • p.matrix := by
  by_cases hn : es = []
  · subst es
    have hf : fs = [] := List.length_eq_zero_iff.mp he.symm
    subst fs
    cases h
    cases g
    exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨ho, hc⟩ := ht h g hn (h.walk.projected d.phase d.advance d.step g.walk rfl he)
  exact (h.carries hd).compare (g.carries hd) ho hc

/-- Full terminal comparison, allowing independent labels and revisits. -/
theorem equal_length (hd : d.Local) (ht : d.Tested)
    (h : Walk d.src d.dst s t es) (g : Walk d.src d.dst s t fs)
    (he : es.length = fs.length) :
    ∃ p q : d.Open s t, d.Evaluates es p ∧ d.Evaluates fs q ∧
      ∃ c : ℂ, c ≠ 0 ∧ q.matrix = c • p.matrix := by
  obtain ⟨p, hp⟩ := evaluation h
  obtain ⟨q, hq⟩ := evaluation g
  exact ⟨p, q, hp, hq, hp.compare hq hd ht he⟩

end System
end Chain
end
end Holant.Residual

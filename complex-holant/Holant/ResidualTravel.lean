import Holant.ResidualWalks
import Holant.ResidualValuedSpectrum

/-!
# Directed walks in common travelling coordinates

A path is written in traversal order. Its matrix acts first by the
leftmost edge, so concatenation reverses the order of multiplication.
The comparison of two paths survives independent edge scalings.
-/

namespace Holant.Residual
open Matrix Classical
noncomputable section

variable {S E D K : Type} [Field K] [Fintype D] [DecidableEq D]
  {src dst : E → S} {es fs : List E}

def motion (M : E → Matrix D D K) : List E → Matrix D D K
  | [] => 1
  | e :: l => motion M l * M e

namespace motion
variable {M : E → Matrix D D K}

theorem append (M : E → Matrix D D K) (es fs : List E) :
    motion M (es ++ fs) = motion M fs * motion M es := by
  induction es with
  | nil => rw [motion, Matrix.mul_one, List.nil_append]
  | cons e l ih => rw [List.cons_append, motion, ih, motion, Matrix.mul_assoc]

theorem single (M : E → Matrix D D K) (e : E) : motion M [e] = M e := by
  rw [motion, motion, Matrix.one_mul]

theorem unit (hu : ∀ e, IsUnit (M e)) (es : List E) : IsUnit (motion M es) := by
  induction es with
  | nil => exact isUnit_one
  | cons e l ih => exact ih.mul (hu e)

theorem det (hd : ∀ e, (M e).det = 1) (es : List E) : (motion M es).det = 1 := by
  induction es with
  | nil => exact det_one
  | cons e l ih => rw [motion, det_mul, ih, hd, one_mul]

theorem scale (M : E → Matrix D D K) {c : E → K} (hc : ∀ e, c e ≠ 0) (es : List E) :
    ∃ z : K, z ≠ 0 ∧ motion (fun e => c e • M e) es = z • motion M es := by
  induction es with
  | nil => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | cons e l ih =>
    obtain ⟨z, hz, he⟩ := ih
    refine ⟨c e * z, mul_ne_zero (hc e) hz, ?_⟩
    rw [motion, motion, he, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

end motion

/-- A graph with no transitions between distinct strongly connected components. -/
def Recurrent (src dst : E → S) := ∀ e, ∃ l, Walk src dst (dst e) (src e) l

theorem Walk.tail {s t : S} {e : E} (h : Walk src dst s t (e :: es)) :
    Walk src dst (dst e) t es := by
  cases h with
  | cons _ he => exact he

theorem recurrent_of_cycles
    (hc : ∀ e, ∃ l, Walk src dst (src e) (src e) (e :: l)) : Recurrent src dst := by
  intro e
  obtain ⟨l, hl⟩ := hc e
  exact ⟨l, hl.tail⟩

namespace Recurrent
variable (h : Recurrent src dst)
include h

theorem reverse {s t : S} (hw : Walk src dst s t es) : ∃ fs, Walk src dst t s fs := by
  induction hw with
  | nil => exact ⟨[], .nil _⟩
  | cons e _ ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨r, hr⟩ := h e
    exact ⟨_, hl.append hr⟩

def component (h : Recurrent src dst) : Setoid S where
  r s t := ∃ es, Walk src dst s t es
  iseqv :=
    { refl := fun s => ⟨[], .nil s⟩
      symm := by rintro _ _ ⟨l, hl⟩; exact h.reverse hl
      trans := by rintro _ _ _ ⟨l, hl⟩ ⟨k, hk⟩; exact ⟨_, hl.append hk⟩ }

def base (h : Recurrent src dst) (s : S) := (Quotient.mk h.component s).out

theorem reachable (s : S) : ∃ es, Walk src dst (h.base s) s es :=
  Quotient.exact (Quotient.out_eq (Quotient.mk h.component s))

theorem common (e : E) : h.base (src e) = h.base (dst e) :=
  congrArg Quotient.out (Quotient.sound (s := h.component) ⟨[e], Walk.step e⟩)

end Recurrent

def Coherent (src dst : E → S) (M : E → Matrix D D K) :=
  ∀ {s t es fs}, Walk src dst s t es → Walk src dst s t fs → es.length = fs.length →
    ∃ z : K, motion M fs = z • motion M es

namespace Coherent
variable {M : E → Matrix D D K} (h : Coherent src dst M)
include h

theorem scale {c : E → K} (hc : ∀ e, c e ≠ 0) :
    Coherent src dst (fun e => c e • M e) := by
  intro s t es fs he hf hl
  obtain ⟨z, hz⟩ := h he hf hl
  obtain ⟨a, ha, he'⟩ := motion.scale M hc es
  obtain ⟨b, _, hf'⟩ := motion.scale M hc fs
  exact ⟨b * z / a, by rw [he', hf', hz, smul_smul, smul_smul, div_mul_cancel₀ _ ha]⟩

def returns (h : Coherent src dst M) (hd : ∀ e, (M e).det = 1) (o : S) : Returns D K where
  atLength n P := ∃ es, Walk src dst o o es ∧ es.length = n ∧ motion M es = P
  nil := ⟨[], .nil _, rfl, rfl⟩
  append := by
    rintro _ _ _ _ ⟨es, he, rfl, rfl⟩ ⟨fs, hf, rfl, rfl⟩
    exact ⟨fs ++ es, hf.append he, by rw [List.length_append, Nat.add_comm], motion.append _ _ _⟩
  det := by rintro _ _ ⟨es, _, _, rfl⟩; exact motion.det hd es
  compare := by
    rintro _ _ _ ⟨es, he, rfl, rfl⟩ ⟨fs, hf, hl, rfl⟩
    exact h he hf hl.symm

theorem base_frame [Nonempty D] [IsAlgClosed K] (hd : ∀ e, (M e).det = 1)
    {O : ValuationSubring K} {o : S} (hs : Walk src dst o o es)
    (hn : es ≠ []) (hu : UniformValue O (motion M es)) :
    ∃ B : Matrix D D K, IsUnit B ∧ ∀ {l}, Walk src dst o o l →
      Unimodular O (B⁻¹ * motion M l * B) := by
  have he : (h.returns hd o).atLength es.length (motion M es) := ⟨es, hs, rfl, rfl⟩
  obtain ⟨B, hb, hv⟩ := Returns.frame_of_uniform (List.length_pos_of_ne_nil hn) he hu
  exact ⟨B, hb, fun {l} hl => hv (l := l.length) ⟨l, hl, rfl, rfl⟩⟩

end Coherent
end
end Holant.Residual

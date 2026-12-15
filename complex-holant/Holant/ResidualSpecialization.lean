import Holant.ResidualReduction
import Holant.ResidualLimitTransport

/-!
# Specialization from independent-slot trees to all prescribed walks

Only the live transitions need be retained from the original tested
system. A pair of independently varying trees defines each two-sided
atom space. On an individual transition, the movement of the reduced
matrix is required only away from the limit. The limit matrices, the
equality of their projective transports and the trace test at every
lap are simultaneous conclusions.
-/

namespace Holant.Residual
open Matrix Classical IsLocalRing Detector
noncomputable section

namespace Detector
variable {k W D : Type} [Field k] [Fintype W] [DecidableEq W] [Fintype D]
  {s : Set k} {z : k}

/-- The root slots are flattened against the selected slots of the
other boundary and all the remaining slots. -/
structure Tree (W k : Type) where
  U : Type
  I : Type
  output : Fintype U
  aux : Fintype I
  tensor : k → Matrix U (W × I) k

attribute [instance] Tree.output Tree.aux

namespace Tree

def space (T : Tree W k) (t : k) := Flat.space (T.tensor t)

def Local (T : Tree W k) (s : Set k) (z : k) : Prop :=
  Regular s z T.tensor ∧ ∀ t ∈ s, Flat.Orbit (T.tensor t) (T.tensor z)

theorem varies {T : Tree W k} (h : T.Local s z) : Varies s z T.space :=
  Flat.varies h.1 h.2

theorem same {P Q : Tree W k} (h : P.Local s z) (g : Q.Local s z) (hs : s.Infinite)
    (he : ∀ t ∈ s, P.space t = Q.space t) : P.space z = Q.space z :=
  (varies h).same (varies g) hs he

end Tree

def TwoSides (s : Set k) (z : k) (A : k → Realization D W k) : Prop :=
  ∃ P Q : Tree W k, P.Local s z ∧ Q.Local s z ∧
    ∀ t ∈ insert z s, (A t).space = P.space t ⊓ Submodule.map flip (Q.space t)

theorem TwoSides.varies {A : k → Realization D W k} (h : TwoSides s z A) :
    Varies s z (fun t => (A t).space) := by
  obtain ⟨P,Q,hp,hq,he⟩ := h
  exact Realization.two_sided (Tree.varies hp) (Tree.varies hq) he

end Detector

namespace Chain.System
variable {S E X E' : Type} {d : System S E X} {O : ValuationSubring ℂ}

/-- Delete any transitions, with an optional relabeling of those retained. -/
def retain (d : System S E X) (g : E' → E) : System S E' X where
  src := d.src ∘ g
  dst := d.dst ∘ g
  phase := d.phase
  advance := d.advance
  step e := d.step (g e)
  V := d.V
  D := d.D
  spaces := d.spaces
  factors := d.factors
  physical := d.physical
  travelling := d.travelling
  site := d.site
  word e := d.word (g e)

variable (g : E' → E)

theorem retain_local (h : d.Local) : (d.retain g).Local := fun e => h (g e)

theorem Evaluates.original {u v : S} {es : List E'} {p : (d.retain g).Open u v}
    (h : (d.retain g).Evaluates es p) : d.Evaluates (es.map g) p := by
  induction h with
  | nil u => exact .nil u
  | cons e _ ih => exact .cons (g e) ih

theorem retain_tested (h : d.Tested) : (d.retain g).Tested := by
  intro u v es fs p q he hf hn hp
  apply h (he.original g) (hf.original g)
  · simpa using hn
  · rw [List.map_map,List.map_map]
    exact hp

namespace AlgebraicFrames
variable (F : d.AlgebraicFrames O)

def retain : (d.retain g).AlgebraicFrames O where
  B := F.B
  c := F.c ∘ g
  unit := F.unit
  over := F.over
  scalar e := F.scalar (g e)
  integral e := F.integral (g e)

namespace Table
variable {F} {hd : d.Local} (R : F.Table hd)

def retain : (F.retain g).Table (retain_local g hd) where
  U e := R.U (g e)
  entry e := R.entry (g e)

theorem reduced_retain (r : ℕ) (e : E') :
    (R.retain g).reduced r e = R.reduced r (g e) := rfl

variable {W : S → Type} [∀ u, Fintype (W u)] [∀ u, DecidableEq (W u)]
  {I : E → Type} [∀ e, Fintype (I e)] {k : Type} [Field k]
  {r : ℕ} {s : Set k} {z : k}

def lift (φ : ResidueField O →+* k) (r : ℕ) (e : E) : Cover.GL k r :=
  Units.map (RingHom.mapMatrix (m := Fin r) φ).toMonoidHom (R.reduced r e)

/-- Simultaneously recover all limiting motions from their off-limit
identities and two-sided algebra presentations. The two sides and
auxiliary indices of different transitions may have unrelated sizes. -/
theorem specialize (ht : d.Tested) (φ : ResidueField O →+* k)
    (hs : s.Infinite) (hr : (r : k) ≠ 0)
    (A : ∀ u, d.dim u = r → k → Realization (Fin r) (W u) k)
    (G : ∀ e, k → Matrix (W (d.dst e)) (W (d.src e) × I e) k)
    (ha : ∀ u h, TwoSides s z (A u h))
    (hg : ∀ e, d.dim (d.src e) = r → Regular s z (G e))
    (hf : ∀ e, d.dim (d.src e) = r → ∀ t ∈ insert z s, Function.Surjective (G e t).mulVec)
    (hi : ∀ e, d.dim (d.src e) = r → Flat.FullInput (G e z))
    (he : ∀ e (h : d.dim (d.src e) = r), ∀ t ∈ s, Flat.Moves (G e t) (A _ h t)
      (A _ ((same_dim hd e).trans h) t) (R.lift φ r e)) :
    ∃ N : E → Cover.GL k r,
      (∀ e (h : d.dim (d.src e) = r), Flat.Moves (G e z) (A _ h z)
        (A _ ((same_dim hd e).trans h) z) (N e)) ∧
      (∀ {u v es fs}, Walk d.src d.dst u v es → Walk d.src d.dst u v fs →
        es.length = fs.length → d.dim u = r → d.dim v = r →
        ∃ c : k, c ≠ 0 ∧ (Cover.read N fs).val = c • (Cover.read N es).val) ∧
      (∀ {u es}, Walk d.src d.dst u u es → d.dim u = r →
        ((Cover.read (R.reduced r) es).val.trace = 0 ↔ (Cover.read N es).val.trace = 0)) := by
  have hh (e) : ∃ T : k → Cover.GL k r, ∀ h : d.dim (d.src e) = r,
      (∀ t ∈ s, T t = R.lift φ r e) ∧
      (∀ t ∈ insert z s, Flat.Moves (G e t) (A _ h t)
        (A _ ((same_dim hd e).trans h) t) (T t)) ∧
      Route s z (A _ h) (A _ ((same_dim hd e).trans h)) T := by
    by_cases h : d.dim (d.src e) = r
    · have hpos : 0 < r := h ▸ d.positive (d.src e)
      let : Nonempty (Fin r) := ⟨⟨0,hpos⟩⟩
      obtain ⟨T,hT⟩ := Flat.extend (M := fun _ => R.lift φ r e) (hg _ h) hs
        (ha _ h).varies (ha _ ((same_dim hd e).trans h)).varies (hf _ h) (hi _ h) (he _ h)
      exact ⟨T,fun _ => hT⟩
    · exact ⟨fun _ => 1,fun h' => (h h').elim⟩
  choose T hT using hh
  let L : R.Family W r φ s z :=
    { algebra := A
      localOp := fun t e => T e t
      varies := fun u h => (ha u h).varies
      localRoute := fun e h => (hT e h).2.2
      agrees := fun t ht e h => ⟨1,one_ne_zero,by
        rw [(hT e h).1 t ht, one_smul]; rfl⟩ }
  exact ⟨L.localOp z,fun e h => (hT e h).2.1 z (Set.mem_insert _ _),
    fun p q hl hu hv => L.projective ht hs p q hl hu hv,
    fun p hu => L.trace hs p hu hr⟩

end Table
end AlgebraicFrames
end Chain.System
end
end Holant.Residual

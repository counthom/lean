import Holant.Wires

/-!
# Finite derivations of lists

Rules are relational. A change of basis replaces the complete list.
Power words have a fixed number of positions with independently variable
exponents. In particular there is no constructor for taking the adjoint of
an arbitrary available tensor, taking a linear span, or using a free unary.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I : Type}

/-- Sign changes use the inverse transpose. The same matrix is used at
every occurrence of a type in all tables. -/
structure Change where
  atSlot : (I : Type) → ℕ → Bool → Sq I
  pairing : ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ),
    (atSlot I n true)ᵀ * atSlot I n false = 1

def Change.matrix (g : Change) : {I : Type} → Bundle I → Sq I
  | _, .empty => 1
  | _, @Bundle.atom I n s _ _ => g.atSlot I n s
  | _, .pair v w => g.matrix v ⊗ₖ g.matrix w

def Change.apply (g : Change) (t : Table) : t.ι → ℂ :=
  letI : Fintype t.ι := @Fintype.ofFinite _ t.slots.finite
  (g.matrix t.slots) *ᵥ t.val

/-- Coordinates of all the names in one common affine space. -/
abbrev Positions (Γ : Menu) := Σ i : Fin Γ.length, (Γ.get i).ι
abbrev Values (Γ : Menu) := (i : Fin Γ.length) → (Γ.get i).ι → ℂ

def orbit (Γ : Menu) : Set (Values Γ) :=
  Set.range fun g : Change => fun i => g.apply (Γ.get i)

def changed (Γ : Menu) (v : Values Γ) : Menu :=
  List.ofFn fun i => tab (Γ.get i).slots (v i)

def inOrbitClosure (Γ : Menu) (v : Values Γ) : Prop :=
  v ∈ zClosure (fun u (i : Positions Γ) => u i.1 i.2) (orbit Γ)

/-- A list of square matrices with flags for the variable positions. -/
abbrev Word (A : Type) := List (Sq A × Bool)

/-- Each variable occurrence chooses a fresh exponent, even if its base
matrix occurs more than once. -/
def products [Fintype A] [DecidableEq A] : Word A → Set (Sq A)
  | [] => {1}
  | (M,flag) :: w =>
    {R | ∃ n : ℕ, ∃ P ∈ products w, R = (if flag then M ^ n else M) * P}

def wordClosure [Fintype A] [DecidableEq A] (w : Word A) : Set (Sq A) :=
  zClosure entries {R | ∃ c : ℂ, ∃ M ∈ products w, R = c • M}

theorem PowerPoint.word [Fintype A] [DecidableEq A] {M N : Sq A} (h : PowerPoint M N) :
    N ∈ wordClosure [(M,true)] := by
  refine zClosure_mono ?_ h
  rintro _ ⟨n,rfl⟩
  exact ⟨1,_,⟨n+1, 1, rfl, by simp⟩, (one_smul ℂ _).symm⟩

/-- A direct sum by complementary idempotents, without an orthogonality
assumption. -/
structure Sectors (A I : Type) [Fintype A] [Fintype I] where
  proj : I → Sq A
  nonzero : ∀ i, proj i ≠ 0
  disjoint : ∀ i j, proj i * proj j = if i = j then proj i else 0
  total : ∑ i, proj i = 1

def agreement [Fintype I] (q : I → Sq A) : Sq (A × A) := ∑ i, q i ⊗ₖ q i

def control [Finite I] [Nonempty I] (n : ℕ) (s : Bool) (a : Bundle A)
    (q : I → Sq A) : Table :=
  tab (Bundle.atom I n s ⊙ₕ a ⊙ₕ a.dual) (fun p => q p.1 p.2.1 p.2.2)

def pin [Finite I] [Nonempty I] (n : ℕ) (s : Bool) (i : I) : Table :=
  tab (Bundle.atom I n s) (fun j => if i = j then 1 else 0)

def allEq (i : I) : {m : ℕ} → Tuple I m → Prop
  | 0, _ => True
  | _+1, x => x.1 = i ∧ allEq i x.2

def copy [Fintype I] [Nonempty I] (n m : ℕ) (s : Fin m → Bool) : Table :=
  tab (signed I n m s) (fun j => ∑ i : I, if allEq i j then 1 else 0)

/-- Finitely many of the following names may be added at a sector step. -/
inductive LabelOp {A I : Type} [Fintype I] [Nonempty I] (n : ℕ)
    (a : Bundle A) (q : I → Sq A) : Table → Prop
  | read (s : Bool) : LabelOp n a q (control n s a q)
  | fix (s : Bool) (i : I) : LabelOp n a q (pin n s i)
  | equality (m : ℕ) (s : Fin m → Bool) : LabelOp n a q (copy (I := I) n m s)

namespace Unfold

/-- The factor dimensions may vary with the sector. -/
structure Parts (I : Type) where
  U : I → Type
  W : I → Type
  [finU : ∀ i, Fintype (U i)]
  [finW : ∀ i, Fintype (W i)]
  [neU : ∀ i, Nonempty (U i)]
  [neW : ∀ i, Nonempty (W i)]

attribute [instance] Parts.finU Parts.finW Parts.neU Parts.neW

variable (d : Parts I)
abbrev Left := Σ i, d.U i
abbrev Right := Σ i, d.W i
abbrev Both := Left d × Right d

def pl (i : I) : Sq (Left d) := diagonal fun u => if u.1 = i then 1 else 0
def pr (i : I) : Sq (Right d) := diagonal fun w => if w.1 = i then 1 else 0

def exchange : Sq (Both d × Both d) :=
  Matrix.of fun x y =>
    if y.1.1.1 = y.1.2.1 ∧ y.1.1.1 = y.2.1.1 ∧ y.1.1.1 = y.2.2.1 ∧
      x = ((y.2.1,y.1.2),(y.1.1,y.2.2)) then 1 else 0

variable [Fintype I] [Nonempty I] [Fintype A]
 
instance left_ne (d : Parts I) : Nonempty (Left d) :=
  ⟨⟨Classical.arbitrary I, Classical.arbitrary _⟩⟩

instance right_ne (d : Parts I) : Nonempty (Right d) :=
  ⟨⟨Classical.arbitrary I, Classical.arbitrary _⟩⟩

/-- The new product agrees with the old type on matched sectors.
The two converters vanish on the unmatched part. -/
structure Code (q : I → Sq A) where
  pack : Matrix A (Both d) ℂ
  unpack : Matrix (Both d) A ℂ
  retract : pack * unpack = 1
  image : unpack * pack = ∑ i, pl d i ⊗ₖ pr d i
  respects : ∀ i, pack * (pl d i ⊗ₖ pr d i) * unpack = q i

variable {d} {q : I → Sq A}
def Code.conditional (e : Code d q) : Sq (A × A) :=
  (e.pack ⊗ₖ e.pack) * exchange d * (e.unpack ⊗ₖ e.unpack)

def Code.names (e : Code d q) (a : Bundle A) (n i j : ℕ) : Menu :=
  let u := Bundle.atom (Left d) i true
  let w := Bundle.atom (Right d) j true
  [arrow a (u ⊙ₕ w) e.pack, arrow (u ⊙ₕ w) a e.unpack,
    control n true u (pl d), control n true w (pr d),
    arrow (u ⊙ₕ u) (u ⊙ₕ u) (agreement (pl d)),
    arrow (w ⊙ₕ w) (w ⊙ₕ w) (agreement (pr d))]

end Unfold

/-- The two conversion tensors for an image step. -/
def imageNames [Finite B] [Nonempty B] (a : Bundle A) (n : ℕ)
    (J : Matrix A B ℂ) (L : Matrix B A ℂ) : Menu :=
  let b := Bundle.atom B n true
  [arrow a b J, arrow b a L]

/-- One step, before imposing the common coefficient field condition.
Fresh labels are local to the current list. A discarded name cannot be looked
up later. -/
inductive Move (k : Subfield ℂ) (Γ : Menu) : Menu → Prop
  | wiring (Δ : Menu) (erase : ℕ → ℕ)
      (fixed : ∀ n, ¬ Γ.fresh n → erase n = n)
      (draw : ∀ t ∈ Δ, Draw k Γ (t.slots.rename erase) t.val) : Move k Γ Δ
  | coordinates (v : Values Γ) (h : inOrbitClosure Γ v) : Move k Γ (changed Γ v)
  /-- A nonempty string certifies its own bundle. An empty string
  can only use an identity already drawable on that bundle. -/
  | word {A : Type} [Fintype A] [DecidableEq A] (a : Bundle A) (w : Word A)
      (hw : ∀ t ∈ w, Has k Γ a t.1) (empty : w = [] → Has k Γ a 1)
      (M : Sq A) (h : M ∈ wordClosure w) :
      Move k Γ (arrow a a M :: Γ)
  | image {A B : Type} [Fintype A] [Fintype B] [Nonempty B] [DecidableEq B]
      (a : Bundle A) (n : ℕ) (hn : Γ.fresh n)
      (J : Matrix A B ℂ) (L : Matrix B A ℂ) (h : L * J = 1) (e : Has k Γ a (J * L)) :
      Move k Γ (imageNames a n J L ++ Γ)
  | sectors {A I : Type} [Fintype A] [Fintype I] [Nonempty I]
      (a : Bundle A) (n : ℕ) (hn : Γ.fresh n) (q : Sectors A I)
      (hq : ∀ i j l, q.proj i j l ∈ k)
      (he : Has k Γ (a ⊙ₕ a) (agreement q.proj)) (Δ : Menu)
      (ho : ∀ t ∈ Δ, LabelOp n a q.proj t) : Move k Γ (Δ ++ Γ)
  | unfold {A I : Type} [Fintype A] [Fintype I] [Nonempty I]
      (a : Bundle A) (n i j : ℕ) (hi : Γ.fresh i) (hj : Γ.fresh j) (hne : i ≠ j)
      (q : Sectors A I) (d : Unfold.Parts I) (e : Unfold.Code d q.proj)
      (hread : control n true a q.proj ∈ Γ)
      (he : Has k Γ (a ⊙ₕ a) (agreement q.proj))
      (hs : Has k Γ (a ⊙ₕ a) e.conditional) : Move k Γ (e.names a n i j ++ Γ)

/-- A finite derivation. Every tensor named by a rule must be over k. -/
inductive Reach (k : Subfield ℂ) (Λ : Menu) : Menu → Prop
  | start (h : Λ.over k) : Reach k Λ Λ
  | next {Γ Δ : Menu} : Reach k Λ Γ → Move k Γ Δ → Δ.over k → Reach k Λ Δ

variable {k : Subfield ℂ} {Λ Γ Δ : Menu}

theorem Reach.over (h : Reach k Λ Γ) : Γ.over k := by
  cases h with
  | start h => exact h
  | next _ _ h => exact h

theorem Reach.trans (h : Reach k Λ Γ) (g : Reach k Γ Δ) : Reach k Λ Δ := by
  induction g with
  | start => exact h
  | next _ move ho ih => exact ih.next move ho

theorem Reach.wire (h : Reach k Λ Γ) (hd : ∀ t ∈ Δ, Draw k Γ t.slots t.val) :
    Reach k Λ Δ :=
  h.next (.wiring Δ id (fun _ _ => rfl) (by simpa using hd))
    (fun t ht => (hd t ht).over h.over)

theorem Reach.name (h : Reach k Λ Γ) {a : Bundle A} {x : A → ℂ}
    (d : Draw k Γ a x) : Reach k Λ (tab a x :: Γ) := by
  apply h.wire
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact d
  · exact .named ht

theorem Reach.power [Fintype A] [DecidableEq A] (h : Reach k Λ Γ)
    {a : Bundle A} {M N : Sq A} (d : Has k Γ a M) (p : PowerPoint M N)
    (hk : ∀ i j, N i j ∈ k) : Reach k Λ (arrow a a N :: Γ) := by
  apply h.next (.word a [(M,true)] (by simpa using d) (by simp) N p.word)
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact fun i => hk i.1 i.2
  · exact h.over t ht

theorem Has.named {a : Bundle A} {M : Sq A} (h : arrow a a M ∈ Γ) :
    Has k Γ a M := Draw.named h

end Holant

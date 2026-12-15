import Holant.CopyCoordinates

/-!
# Laws for copy tests in a joint closure

The hidden tuple records changes of basis and their inverses. The visible
tuple consists of a projection, a multiplication, a cup and arbitrary
additional coordinates. We will apply the laws to diagram cones.
-/

open Matrix
noncomputable section
namespace Holant.Jets.Pattern
open Multiplication

abbrev Visible (A I : Type) := Slots A ((A × A × A) ⊕ (A × A) ⊕ I)
abbrev Source (A I H : Type) := (H → ℂ) → Sq A → ProductMap A → Sq A → (I → ℂ) → Prop
abbrev Decor (A B I : Type) := (A × B) ⊕ (B × A) ⊕ I
abbrev Smaller (A B I : Type) := Multiplication.Data B (Decor A B I)

variable {A B I H : Type}

def record (P : Sq A) (M : ProductMap A) (C : Sq A) (x : I → ℂ) : Visible A I → ℂ :=
  Sum.elim (flat P) (Sum.elim (fun t => M t.2.1 (t.1,t.2.2)) (Sum.elim (flat C) x))

def product (v : Visible A I → ℂ) : ProductMap A :=
  of fun j i => v (.inr (.inl (i.1,j,i.2)))
def bowl (v : Visible A I → ℂ) : Sq A := of fun j i => v (.inr (.inr (.inl (j,i))))
def extra (v : Visible A I → ℂ) (i : I) := v (.inr (.inr (.inr i)))

def source (D : Source A I H) : Set (H ⊕ Visible A I → ℂ) :=
  {z | D (z ∘ Sum.inl) (block (erase z)) (product (erase z)) (bowl (erase z)) (extra (erase z))}

def decorate (J : Matrix A B ℂ) (L : Matrix B A ℂ) (x : I → ℂ) : Decor A B I → ℂ :=
  Sum.elim (fun t => J t.1 t.2) (Sum.elim (fun t => L t.1 t.2) x)

def inj (v : Decor A B I → ℂ) : Matrix A B ℂ := of fun i j => v (.inl (i,j))
def ret (v : Decor A B I → ℂ) : Matrix B A ℂ := of fun i j => v (.inr (.inl (i,j)))
def aux (v : Decor A B I → ℂ) (i : I) := v (.inr (.inr i))

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

structure Laws (D : Source A I H) (B : Type) [Fintype B] [DecidableEq B] : Prop where
  closed : zClosure id (source D) ⊆ source D
  powers : ∀ {w P M C x}, D w P M C x → ∀ n : ℕ, D w (P^(n+1)) M C x
  cut : ∀ {w P M C x}, D w P M C x → D w P (change P P M) (cupChange P C) x
  iterate : ∀ {w} {J : Matrix A B ℂ} {L : Matrix B A ℂ} {T : Letters B ℂ} {C x},
    L * J = 1 → D w (J*L) (change J L (tensor T)) (cupChange J C) x →
    ∀ l, D w (J*L) (change J L (tensor (sequence C T l))) (cupChange J C) x

def expand (z : H ⊕ Smaller A B I → ℂ) : H ⊕ Visible A I → ℂ :=
  let v := erase z
  let J := inj (rest v)
  let L := ret (rest v)
  Sum.elim (z ∘ Sum.inl) (record (J*L) (change J L (tensor (letters v)))
    (cupChange J (cup v)) (aux (rest v)))

def compressed (D : Source A I H) (B : Type) [Fintype B] [DecidableEq B] :
    Set (H ⊕ Smaller A B I → ℂ) :=
  {z | ret (rest (erase z)) * inj (rest (erase z)) = 1 ∧ expand z ∈ source D}

def good (D : Source A I H) (B : Type) [Fintype B] [DecidableEq B] :
    Set (Decor A B I → ℂ) :=
  {v | ret v * inj v = 1 ∧ ∃ w C, IsUnit C ∧
    D w (inj v * ret v) (change (inj v) (ret v) (tensor (Multiplication.copy B ℂ)))
      (cupChange (inj v) C) (aux v)}

variable {D : Source A I H}

theorem Laws.flexible (h : Laws D B) : Flexible (compressed D B) := by
  intro z hz l U V
  exact ⟨hz.1,h.iterate (w := z ∘ Sum.inl) (T := letters (erase z)) (C := cup (erase z))
    (x := aux (rest (erase z))) hz.1 hz.2 l⟩

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem poly_expand : ∀ i, PolyFn id (fun z : H ⊕ Smaller A B I → ℂ => expand z i) := by
  have j : PolyMatrix id (fun z : H ⊕ Smaller A B I → ℂ => inj (rest (erase z))) :=
    fun i j => PolyFn.var (id : (H ⊕ Smaller A B I → ℂ) → _) (.inr (.inr (.inr (.inr (.inr (.inl (i,j)))))))
  have l : PolyMatrix id (fun z : H ⊕ Smaller A B I → ℂ => ret (rest (erase z))) :=
    fun i j => PolyFn.var (id : (H ⊕ Smaller A B I → ℂ) → _) (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i,j))))))))
  have m : PolyMatrix id (fun z : H ⊕ Smaller A B I → ℂ => tensor (letters (erase z))) :=
    fun j t => PolyFn.var (id : (H ⊕ Smaller A B I → ℂ) → _) (.inr (.inl (t.1,j,t.2)))
  have c : PolyMatrix id (fun z : H ⊕ Smaller A B I → ℂ => cup (erase z)) :=
    fun i j => PolyFn.var (id : (H ⊕ Smaller A B I → ℂ) → _) (.inr (.inr (.inl (i,j))))
  rintro (t|⟨a,b⟩|⟨a,b,c'⟩|⟨a,b⟩|i)
  · exact PolyFn.var (id : (H ⊕ Smaller A B I → ℂ) → _) (.inl t)
  · exact j.mul l a b
  · exact poly_change j l m b (a,c')
  · exact poly_cup j c a b
  exact PolyFn.var (id : (H ⊕ Smaller A B I → ℂ) → _) (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))

theorem Laws.compressed_closed (h : Laws D B) :
    zClosure id (compressed D B) ⊆ compressed D B := by
  intro z hz
  constructor
  · have j : PolyMatrix id (fun z : H ⊕ Smaller A B I → ℂ => inj (rest (erase z))) :=
      fun i j => PolyFn.var (id : (H ⊕ Smaller A B I → ℂ) → _) (.inr (.inr (.inr (.inr (.inr (.inl (i,j)))))))
    have l : PolyMatrix id (fun z : H ⊕ Smaller A B I → ℂ => ret (rest (erase z))) :=
      fun i j => PolyFn.var (id : (H ⊕ Smaller A B I → ℂ) → _) (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i,j))))))))
    exact (l.mul j).equal (.const _ 1) hz fun _ hw => hw.1
  apply h.closed
  exact zClosure_map (F := expand) poly_expand hz (fun _ hw => mem_zClosure hw.2)

end Holant.Jets.Pattern

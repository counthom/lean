import Holant.PatternLaws

/-!
# Projection followed by copy correction

A frame at the specified point is retained in the visible coordinates.
The choice of auxiliary frame made by the trace iteration is absorbed
into this frame before forgetting the multiplication and cup.
-/

open Matrix
noncomputable section
namespace Holant.Jets.Pattern
open Multiplication

variable {A B I H : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {D : Source A I H} {J : Matrix A B ℂ} {L : Matrix B A ℂ} {x : I → ℂ}

abbrev Large (A B I : Type) := Framed A B (Visible A I → ℂ)

def compress (y : Large A B I) : Smaller A B I → ℂ :=
  point (unpack (change y.2.2 y.2.1 (product y.1))) (cupChange y.2.2 (bowl y.1))
    1 1 (decorate y.2.1 y.2.2 (extra y.1))

omit [DecidableEq A] [Fintype B] in
theorem poly_compress : ∀ i, PolyFn (readFrame id) (fun y : Large A B I => compress y i) := by
  let c : Large A B I → _ := readFrame id
  have j : PolyMatrix c (fun y => y.2.1) := by
    exact fun i k => PolyFn.var c (.inr (.inl (i,k)))
  have l : PolyMatrix c (fun y => y.2.2) := fun i k => PolyFn.var c (.inr (.inr (i,k)))
  have m : PolyMatrix c (fun y => product y.1) :=
    fun a t => PolyFn.var c (.inl (.inr (.inl (t.1,a,t.2))))
  have b : PolyMatrix c (fun y => bowl y.1) :=
    fun a t => PolyFn.var c (.inl (.inr (.inr (.inl (a,t)))))
  rintro (⟨a,t,u⟩|⟨a,t⟩|⟨a,t⟩|⟨a,t⟩|⟨a,t⟩|⟨a,t⟩|i)
  · exact poly_change l j m t (a,u)
  · exact poly_cup l b a t
  · exact PolyFn.const c ((1 : Sq B) a t)
  · exact PolyFn.const c ((1 : Sq B) a t)
  · exact j a t
  · exact l a t
  exact PolyFn.var c (.inl (.inr (.inr (.inr i))))

def pattern (J : Matrix A B ℂ) (L : Matrix B A ℂ) (x : I → ℂ) : Visible A I → ℂ :=
  record (J*L) (change J L (tensor (Multiplication.copy B ℂ))) (cupChange J 1) x

theorem Laws.projected [Finite I] [Finite H] (h : Laws D B) (e : L*J = 1)
    (hx : pattern J L x ∈ zClosure id (erase '' source D)) :
    point (Multiplication.copy B ℂ) 1 1 1 (decorate J L x) ∈
      zClosure id (erase '' compressed D B) := by
  have hp : IsIdempotentElem (block (pattern J L x)) := by
    change J*L*(J*L) = J*L
    rw [Matrix.mul_assoc,← Matrix.mul_assoc L,e,Matrix.one_mul]
  have hv := project (V := source D)
    (fun z hz n => h.powers (w := z ∘ Sum.inl) (P := block (erase z))
      (M := product (erase z)) (C := bowl (erase z)) (x := extra (erase z)) hz n) hx hp
  have hf := frame_limit (P := block)
    (fun i j => PolyFn.var (id : (Visible A I → ℂ) → _) (.inl (i,j))) hv
    (by rintro _ ⟨z,hz,rfl⟩; exact hz.2) e rfl
  have ht : compress (pattern J L x,J,L) =
      point (Multiplication.copy B ℂ) 1 1 1 (decorate J L x) := by
    change point (unpack (change L J (change J L (tensor (Multiplication.copy B ℂ)))))
      (cupChange L (cupChange J 1)) 1 1 (decorate J L x) = _
    rw [change_cancel e,cup_cancel e]
    rfl
  rw [← ht]
  apply zClosure_map (F := compress) poly_compress hf
  rintro ⟨_,U,V⟩ ⟨⟨z,hz,rfl⟩,he,hp'⟩
  have hs := h.cut (w := z ∘ Sum.inl) (M := product (erase z)) (P := block (erase z))
    (C := bowl (erase z)) (x := extra (erase z)) (h.closed hz.1)
  change block (erase z) = U * V at hp'
  rw [hp'] at hs
  apply mem_zClosure
  refine ⟨Sum.elim (z ∘ Sum.inl) (compress (erase z,U,V)),⟨he,?_⟩,rfl⟩
  change D (z ∘ Sum.inl) (U*V) (change U V (change V U (product (erase z))))
    (cupChange U (cupChange V (bowl (erase z)))) (extra (erase z))
  rw [change_comp,cup_comp]
  exact hs

def recover (v : Smaller A B I → ℂ) : Decor A B I → ℂ :=
  decorate (inj (rest v) * toFrame v) (ofFrame v * ret (rest v)) (aux (rest v))

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
theorem poly_recover : ∀ i, PolyFn id (fun y : Smaller A B I → ℂ => recover y i) := by
  let c := (id : (Smaller A B I → ℂ) → _)
  have j : PolyMatrix c (fun y => inj (rest y)) :=
    fun a b => PolyFn.var c (.inr (.inr (.inr (.inr (.inl (a,b))))))
  have l : PolyMatrix c (fun y => ret (rest y)) :=
    fun a b => PolyFn.var c (.inr (.inr (.inr (.inr (.inr (.inl (a,b)))))))
  have u : PolyMatrix c toFrame := fun a b => PolyFn.var c (.inr (.inr (.inl (a,b))))
  have v : PolyMatrix c ofFrame := fun a b => PolyFn.var c (.inr (.inr (.inr (.inl (a,b)))))
  rintro (⟨a,b⟩|⟨a,b⟩|i)
  · exact j.mul u a b
  · exact v.mul l a b
  exact PolyFn.var c (.inr (.inr (.inr (.inr (.inr (.inr i))))))

omit [DecidableEq A] in
theorem from_exact {v : Smaller A B I → ℂ} {w : H → ℂ}
    (hs : Sum.elim w v ∈ compressed D B) (he : Exact v) (hc : IsUnit (cup v)) :
    recover v ∈ good D B := by
  let U := toFrame v
  let V := ofFrame v
  let E := inj (rest v)
  let F := ret (rest v)
  have ht : F * E = 1 := hs.1
  have huv : U*V = 1 := he.1
  have hvu : V*U = 1 := he.2.1
  have hv : IsUnit V := V.isUnit_iff_isUnit_det.mpr (isUnit_det_of_left_inverse huv)
  have hm : tensor (letters v) = change U V (tensor (Multiplication.copy B ℂ)) := by
    rw [standard,show letters v = fun i => U * column V i * V from funext he.2.2]
  have hw : D w (E*F) (change E F (tensor (letters v))) (cupChange E (cup v))
      (aux (rest v)) := hs.2
  constructor
  · change V * F * (E * U) = 1
    rw [Matrix.mul_assoc,← Matrix.mul_assoc F,ht,Matrix.one_mul,hvu]
  refine ⟨w,cupChange V (cup v),(hv.mul hc).mul ((Matrix.isUnit_transpose _).mpr hv),?_⟩
  change D w (E*U*(V*F)) (change (E*U) (V*F) (tensor (Multiplication.copy B ℂ)))
    (cupChange (E*U) (cupChange V (cup v))) (aux (rest v))
  rw [cup_comp,Matrix.mul_assoc E U V,huv,Matrix.mul_one,Matrix.mul_assoc E U,
    ← Matrix.mul_assoc U V F,huv,Matrix.one_mul,← change_comp,← hm]
  exact hw

/-- All polynomial open tests in the specified frame can be met before closure.
The cup need only be invertible in this conclusion. -/
theorem Laws.lift [Finite I] [Finite H] (h : Laws D B) (e : L*J = 1)
    (hx : pattern J L x ∈ zClosure id (erase '' source D)) :
    decorate J L x ∈ zClosure id (good D B) := by
  let v : Smaller A B I → ℂ := point (Multiplication.copy B ℂ) 1 1 1 (decorate J L x)
  have hf := Multiplication.lift h.flexible (h.projected e hx)
  have hc : PolyFn id (fun y : Smaller A B I → ℂ => (cup y).det) :=
    PolyFn.det fun i j => PolyFn.var (id : (Smaller A B I → ℂ) → _) (.inr (.inl (i,j)))
  have hn : (cup v).det ≠ 0 := by change (1 : Sq B).det ≠ 0; rw [det_one]; exact one_ne_zero
  have hv : recover v = decorate J L x := by
    change decorate (J*1) (1*L) x = _
    rw [Matrix.mul_one,Matrix.one_mul]
  rw [← hv]
  apply zClosure_map (F := recover) poly_recover (hc.on_open hf hn)
  rintro _ ⟨⟨z,hz,rfl⟩,hne⟩
  have he : Sum.elim (z ∘ Sum.inl) (erase z) = z := by funext t; cases t <;> rfl
  apply mem_zClosure
  exact from_exact (w := z ∘ Sum.inl) (by rw [he]; exact h.compressed_closed hz.1) hz.2
    ((cup (erase z)).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hne))

end Holant.Jets.Pattern

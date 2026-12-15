import Holant.BlockRanks

/-!
# Singular gates for which the rank test alone would be misleading

On a pair of two-dimensional spaces the pure state with Schmidt
coefficients 3/5 and 4/5 gives one sector. Projection onto the two
matching classical labels gives two sectors.
-/

open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Holant.Examples
open Classical

private def coord {J : Type} (f : J → Bool) : Matrix Bool J ℂ :=
  Matrix.of fun b j => if b = f j then 1 else 0

private theorem coord_frame {J : Type} {f : J → Bool} (h : Function.Injective f) :
    Frame (coord f) := by
  ext i j
  simp [mul_apply,coord,one_apply,h.eq_iff]
  by_cases e : i = j <;> simp [e,Ne.symm]

def pureShape : Shape where
  X := Unit
  S := fun _ => Bool
  U := fun _ => Unit
  V := fun _ => Unit
  s₀ _ := false
  u₀ _ := ()
  v₀ _ := ()

def schmidt (b : Bool) : ℂ := if b then 4/5 else 3/5

def purePair : PairData Bool Bool where
  d := pureShape
  L := coord (fun i => i.2.1)
  R := coord (fun i => i.2.1)
  left_frame := coord_frame (by rintro ⟨⟨⟩,i,⟨⟩⟩ ⟨⟨⟩,j,⟨⟩⟩ (rfl : i = j); rfl)
  right_frame := coord_frame (by rintro ⟨⟨⟩,i,⟨⟩⟩ ⟨⟨⟩,j,⟨⟩⟩ (rfl : i = j); rfl)
  p := fun _ => schmidt
  q := fun _ _ => 1
  r := fun _ _ => 1
  hp := by rintro _ i; cases i <;> norm_num [schmidt]
  hq := fun _ _ => one_ne_zero
  hr := fun _ _ => one_ne_zero

theorem pure_entries (i j : Bool) (x : purePair.d.aux) :
    purePair.mat (i,j) x = if i = j then schmidt i else 0 := by
  rcases x with ⟨x,u,v⟩
  rw [PairData.mat_apply]
  change (∑ b : Bool, (if i = b then (1 : ℂ) else 0) * (if j = b then 1 else 0) *
    (schmidt b * 1 * 1)) = _
  cases i <;> cases j <;> simp

theorem pure_frame : Frame purePair.mat := by
  ext ⟨⟨⟩,⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩,⟨⟩⟩
  simp only [one_apply,mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    conjTranspose_apply,pure_entries,schmidt]
  norm_num [show star (4 / 5 : ℂ) = 4/5 by norm_num [star_div₀],
    show star (3 / 5 : ℂ) = 3/5 by norm_num [star_div₀]]

theorem entangled_projector :
    BlockForm purePair.gate ∧ OrthProj purePair.gate ∧ purePair.gate.rank = 1 ∧
    (gateFlattening purePair.gate).rank = 4 := by
  refine ⟨⟨purePair,rfl⟩,pure_frame.proj,?_,?_⟩
  · rw [PairData.ordinary_rank]
    change (∑ _ : Unit, Fintype.card Unit * Fintype.card Unit) = 1
    simp
  rw [PairData.flattening_rank]
  change (∑ _ : Unit, Fintype.card Bool ^ 2) = 4
  norm_num

def classicalShape : Shape where
  X := Bool
  S := fun _ => Unit
  U := fun _ => Unit
  V := fun _ => Unit
  s₀ _ := ()
  u₀ _ := ()
  v₀ _ := ()

def matchedPair : PairData Bool Bool where
  d := classicalShape
  L := coord (fun i => i.1)
  R := coord (fun i => i.1)
  left_frame := coord_frame (by rintro ⟨i,⟨⟩,⟨⟩⟩ ⟨j,⟨⟩,⟨⟩⟩ (rfl : i = j); rfl)
  right_frame := coord_frame (by rintro ⟨i,⟨⟩,⟨⟩⟩ ⟨j,⟨⟩,⟨⟩⟩ (rfl : i = j); rfl)
  p := fun _ _ => 1
  q := fun _ _ => 1
  r := fun _ _ => 1
  hp := fun _ _ => one_ne_zero
  hq := fun _ _ => one_ne_zero
  hr := fun _ _ => one_ne_zero

theorem matched_entries (i j : Bool) (x : matchedPair.d.aux) :
    matchedPair.mat (i,j) x = if i = x.1 ∧ j = x.1 then 1 else 0 := by
  rcases x with ⟨x,u,v⟩
  rw [PairData.mat_apply]
  let : Unique (matchedPair.d.S x) := inferInstanceAs (Unique Unit)
  rw [Fintype.sum_unique]
  cases i <;> cases j <;> cases x <;> simp [matchedPair,classicalShape,coord]

theorem matched_frame : Frame matchedPair.mat := by
  ext ⟨i,⟨⟩,⟨⟩⟩ ⟨j,⟨⟩,⟨⟩⟩
  rw [mul_apply,Fintype.sum_prod_type]
  simp only [conjTranspose_apply,matched_entries]
  cases i <;> cases j <;> simp [one_apply] <;> intro h <;>
    have h' := congrArg (fun x : matchedPair.d.aux => x.1) h <;> contradiction

theorem classical_projector :
    BlockForm matchedPair.gate ∧ OrthProj matchedPair.gate ∧ matchedPair.gate.rank = 2 ∧
    (gateFlattening matchedPair.gate).rank = 2 := by
  refine ⟨⟨matchedPair,rfl⟩,matched_frame.proj,?_,?_⟩
  · rw [PairData.ordinary_rank]
    change (∑ _ : Bool, Fintype.card Unit * Fintype.card Unit) = 2
    simp
  rw [PairData.flattening_rank]
  change (∑ _ : Bool, Fintype.card Unit ^ 2) = 2
  simp

end Holant.Examples

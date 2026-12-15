import Holant.ConeOps
import Holant.SandwichLift

/-!
# An oblique implementation of an idempotent in the cone

The new encoders are actual gates. The specified maps are recovered in
the new cones. For the left inverse the simple identity R X P = L suffices.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {k : Subfield ℂ} {Γ Δ : Menu} {a : Bundle A} {b : Bundle B}
  {J T : Matrix A B ℂ} {L R : Matrix B A ℂ} {X Z : Sq A}

structure Bridge (k : Subfield ℂ) (Γ : Menu) (a : Bundle A)
    (J : Matrix A B ℂ) (L : Matrix B A ℂ) (X Z : Sq A) : Prop where
  left : L*J = 1
  point : ConeMap k Γ a a (J*L)
  first : Has k Γ a X
  last : Has k Γ a Z
  unit : IsUnit (L*X*J)
  second : IsUnit (L*X*Z*J)
  both : IsUnit ((L*X*Z)*(X*J))
  project : Admits k Γ a a (X*J * (((L*X*Z)*(X*J))⁻¹ * (L*X*Z)))

def tilted (J : Matrix A B ℂ) (L : Matrix B A ℂ) (X Z : Sq A) :=
  ((L*X*Z)*(X*J))⁻¹ * (L*X*Z)

theorem ConeMap.bridge [Nonempty B] (h : ConeMap k Γ a a (J*L)) (he : L*J = 1)
    (hg : Γ.over k) (hj : Over k J) (hl : Over k L) :
    ∃ X Z, Bridge k Γ a J L X Z := by
  obtain ⟨X,hx,hu,hmin⟩ := h.minimal he
  obtain ⟨Z,hz,hh,hv⟩ := h.auxiliary he hu
  rw [Matrix.mul_assoc _ X J] at hh
  refine ⟨X,Z,he,h,hx,hz,hu,hv,hh,?_⟩
  have ho := HasMap.over hx hg
  have hd := (h.sandwich hg hj hl hx hu hmin).mul (HasMap.admits hz)
  have he' : X*(J*L)*X*Z = X*J*(L*X*Z) := by simp only [Matrix.mul_assoc]
  rw [he'] at hd
  exact hd.project (ho.mul hj) ((hl.mul ho).mul (HasMap.over hz hg)) hh

namespace Bridge
variable (h : Bridge k Γ a J L X Z)
include h
omit [DecidableEq A]

theorem retract : tilted J L X Z * (X*J) = 1 := by
  rw [tilted,Matrix.mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h.both)]

theorem through : IsUnit (tilted J L X Z * (J*L) * (X*J)) := by
  have ht := h.both
  have hi : IsUnit (((L*X*Z)*(X*J))⁻¹) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse
      (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ht)))
  unfold tilted
  convert (hi.mul h.second).mul h.unit using 1
  simp only [Matrix.mul_assoc]

theorem over (hg : Γ.over k) (hj : Over k J) (hl : Over k L) :
    Over k (X*J) ∧ Over k (tilted J L X Z) := by
  have ho := HasMap.over h.first hg
  have hv := (hl.mul ho).mul (HasMap.over h.last hg)
  exact ⟨ho.mul hj,((hv.mul (ho.mul hj)).inv h.both).mul hv⟩

theorem recover (e : Extends k Γ Δ) (ht : HasMap k Δ a b (X*J))
    (hr : HasMap k Δ b a (tilted J L X Z)) :
    ConeMap k Δ a b J ∧ ConeMap k Δ b a L := by
  have hp := h.point.keep e
  have hx := (coneMap_of_has h.first).keep e
  have hl : ConeMap k Δ b a L := by
    have hh := ((coneMap_of_has hr).mul hx).mul hp
    rwa [← Matrix.mul_assoc,Matrix.mul_assoc _ X J,h.retract,Matrix.one_mul] at hh
  have hk := hl.mul (coneMap_of_has ht)
  rw [← Matrix.mul_assoc] at hk
  have hh := (hp.mul (coneMap_of_has ht)).mul (hk.inverse h.unit)
  rw [Matrix.mul_assoc J,← Matrix.mul_assoc L,Matrix.mul_assoc J,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.unit),Matrix.mul_one] at hh
  exact ⟨hh,hl⟩

theorem adjoints (e : Extends k Γ Δ) (hs : StableCones k Γ) (he : L = Jᴴ)
    (hj : ConeMap k Δ a b J) (hl : ConeMap k Δ b a L) :
    ConeMap k Δ b a (X*J)ᴴ ∧ ConeMap k Δ a b (tilted J L X Z)ᴴ := by
  have hx := ((coneMap_of_has h.first).adjoint hs).keep e
  have hz := ((coneMap_of_has h.last).adjoint hs).keep e
  have hj' : ConeMap k Δ b a Jᴴ := he ▸ hl
  have hl' : ConeMap k Δ a b Lᴴ := by rw [he,conjTranspose_conjTranspose]; exact hj
  have ht : ConeMap k Δ b a (X*J)ᴴ := by rw [conjTranspose_mul]; exact hj'.mul hx
  have hu : ConeMap k Δ a b (L*X*Z)ᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul]
    exact hz.mul (hx.mul hl')
  have hk : ConeMap k Δ b b ((L*X*Z)*(X*J))ᴴ := by rw [conjTranspose_mul]; exact ht.mul hu
  refine ⟨ht,?_⟩
  rw [tilted,conjTranspose_mul,conjTranspose_nonsing_inv]
  exact hu.mul (hk.inverse ((isUnit_conjTranspose _).mpr h.both))

end Bridge

/-- The extension retains exactly the old names and the two physical
converters. This prevents intermediate names from creating an unwanted
adjoint obligation. -/
theorem ConeMap.oblique [Nonempty B] (h : ConeMap k Γ a a (J*L)) (he : L*J = 1)
    (hg : Γ.over k) (hj : Over k J) (hl : Over k L) :
    ∃ (Δ : Menu) (b : Bundle B) (T : Matrix A B ℂ) (R : Matrix B A ℂ),
      Extends k Γ Δ ∧ R*T = 1 ∧ IsUnit (R*(J*L)*T) ∧
      HasMap k Δ a b T ∧ HasMap k Δ b a R ∧
      ConeMap k Δ a b J ∧ ConeMap k Δ b a L ∧
      (StableCones k Γ → L = Jᴴ → StableCones k Δ) := by
  obtain ⟨X,Z,d⟩ := h.bridge he hg hj hl
  obtain ⟨Λ,f,hf⟩ := d.project.realize hg
  obtain ⟨hu,hv⟩ := d.over hg hj hl
  obtain ⟨Ω,b,g,ht,hr⟩ := Extends.image f.over hu hv d.retract hf
  let Δ : Menu := arrow a b (X*J) :: arrow b a (tilted J L X Z) :: Γ
  have e : Extends k Γ Δ := by
    refine ⟨(f.trans g).reach.wire ?_, fun _ h => .tail _ (.tail _ h)⟩
    intro t ht'
    rcases List.mem_cons.mp ht' with rfl|ht'
    · exact ht
    rcases List.mem_cons.mp ht' with rfl|ht'
    · exact hr
    exact .named ((f.trans g).keep ht')
  have ht' : HasMap k Δ a b (X*J) := .named List.mem_cons_self
  have hr' : HasMap k Δ b a (tilted J L X Z) := .named (.tail _ List.mem_cons_self)
  obtain ⟨hj',hl'⟩ := d.recover e ht' hr'
  refine ⟨Δ,b,_,_,e,d.retract,d.through,ht',hr',hj',hl',fun hs he => ?_⟩
  obtain ⟨h₁,h₂⟩ := d.adjoints e hs he hj' hl'
  apply NamedAdjoints.stable
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact ConeMap.reversed (T := X*J) h₁
  rcases List.mem_cons.mp ht with rfl|ht
  · exact ConeMap.reversed (T := tilted J L X Z) h₂
  exact (hs (actual (Draw.named ht))).keep e

end Holant.Replica

import Holant.SectorCode
import Holant.ReadControls

/-! # Reading the labelled projections and their adjoints -/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {A B D Z : Type} {a : Bundle A} {d : Bundle D} {z : Bundle Z}
  {Γ : Menu} {k : Subfield ℂ} {F : B → Sq A}

theorem ConeFamily.adjoint {b : Bundle B} (h : ConeFamily k Γ b a F)
    (s : StableCones k Γ) : ConeFamily k Γ b.dual a (fun i => (F i)ᴴ) := by
  have g := s h
  rw [Bundle.dual_pair,Bundle.dual_pair,Bundle.dual_dual] at g
  exact (g.perm (.prod (.refl _) (.comm _ _))).same (fun _ => rfl)

section Adjoint
variable [Fintype B] {L : Matrix B D ℂ} {J : Matrix D B ℂ}

def Coded (k : Subfield ℂ) (Γ : Menu) (d : Bundle D) (L : Matrix B D ℂ)
    (a : Bundle A) (F : B → Sq A) :=
  ConeFamily k Γ d.dual a (readLabel L F)

theorem Coded.adjoint [Fintype D] [DecidableEq B] (h : Coded k Γ d L a F)
    (e : LabelCode k Γ d J L) (s : StableCones k Γ) :
    Coded k Γ d L a (fun i => (F i)ᴴ) := by
  unfold Coded at *
  have g := h.adjoint s
  have ha (r : D) : (readLabel L F r)ᴴ = readLabel (L.map star) (fun i => (F i)ᴴ) r := by
    simp [readLabel,conjTranspose_sum]
  simp_rw [ha] at g
  have hm : L.map star * J.map star = 1 := by
    have hu := congrArg (fun M : Sq B => M.map star) e.retract
    ext i j
    have hi := congrArg (fun M : Sq B => M i j) hu
    simpa [mul_apply,star_sum,one_apply,mul_comm] using hi
  have hf := g.read e.flip
  have he : readLabel (J.map star * L) (readLabel (L.map star) (fun i => (F i)ᴴ)) = readLabel L (fun i => (F i)ᴴ) := by
    funext b
    rw [← read_mul,← Matrix.mul_assoc,hm,Matrix.one_mul]
  rw [he] at hf
  exact hf

end Adjoint
namespace SectorColumns

variable [Fintype Z] [DecidableEq Z] {I : Z → Type} [∀ t, Fintype (I t)]
  {P : ∀ t, I t → Sq A} {L : Matrix (Σ t, I t) D ℂ}

theorem collect (t : Z) (i : D) :
    item (J P * L) t i = ∑ r : I t, L ⟨t,r⟩ i • P t r := by
  ext u v
  rw [item,of_apply,mul_apply,Fintype.sum_sigma,Fintype.sum_eq_single t]
  · simp [J,Matrix.sum_apply,mul_comm]
  · intro j hj
    simp [J,Ne.symm hj]

theorem controlled (e : CopyCone k Γ z) (g : ConeMap k Γ (z ⊙ₕ ends a) d (J P * L)) :
    Coded k Γ d L a (fun i => P i.1 i.2) := by
  apply InCone.same (g.columns.forget e.dual.ones)
  rintro ⟨i,u,v⟩
  simp only [one_mul,collect,readLabel,Fintype.sum_sigma,Matrix.sum_apply]

theorem weighted [Fintype A] {M : Z → Sq A} (e : CopyCone k Γ z)
    (g : ConeMap k Γ (z ⊙ₕ ends a) d (J P * L)) (w : SliceMap k Γ z a a M) :
    Coded k Γ d L a (fun i => P i.1 i.2 * M i.1) := by
  have p := g.columns.perm (.symm (.assoc d.dual a a.dual))
  have b := (p.join (b := a) w e).perm (.assoc d.dual a a.dual)
  apply InCone.same (b.forget e.dual.ones)
  rintro ⟨i,u,v⟩
  change (∑ t, (1 : ℂ) * (item (J P * L) t i * M t) u v) = _
  simp only [one_mul,collect,readLabel,Fintype.sum_sigma,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.sum_apply]

end SectorColumns
end Holant.Replica

import Holant.Encode
import Holant.MeasurementUniform

/-!
# Naming all the finite charts on one menu

The projection of a chart can be adjoined after any compatible
extension. Only the name of its smaller wire is chosen at that point.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical Words

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B]
    {k : Subfield ℂ} {Γ Δ : Menu} {a : Bundle A} {J : Matrix A B ℂ} {L : Matrix B A ℂ}

structure Candidate (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (B : Type)
    [Fintype B] [DecidableEq B] where
  T : Matrix A B ℂ
  R : Matrix B A ℂ
  left : R * T = 1
  overT : Over k T
  overR : Over k R
  project : Admits k Γ a a (T * R)

def Candidate.Named (d : Candidate k Γ a B) (Δ : Menu) :=
  ∃ b : Bundle B, HasMap k Δ a b d.T ∧ HasMap k Δ b a d.R

omit [DecidableEq A] [Nonempty B] in
theorem Candidate.Named.keep {d : Candidate k Γ a B} (h : d.Named Δ) {Λ} (e : Extends k Δ Λ) :
    d.Named Λ := by
  obtain ⟨b,t,r⟩ := h
  exact ⟨b,Draw.mono e.keep t,Draw.mono e.keep r⟩

omit [DecidableEq A] in
theorem Candidate.step (d : Candidate k Γ a B) (e : Extends k Γ Δ) :
    ∃ Λ, Extends k Δ Λ ∧ d.Named Λ := by
  obtain ⟨Ω,f,h⟩ := d.project e
  obtain ⟨Λ,b,u,t,r⟩ := Extends.image f.over d.overT d.overR d.left h
  exact ⟨Λ,f.trans u,b,t,r⟩

variable [IsAlgClosed k]

theorem candidate_at (hg : Γ.over k) (h : ConeMap k Γ a a (J*L)) (he : L*J = 1) :
    ∃ d : Candidate k Γ a B, IsUnit (d.R * (J*L) * d.T) := by
  let z : (A × B) ⊕ (B × A) → ℂ := Sum.elim (fun t => J t.1 t.2) (fun t => L t.1 t.2)
  obtain ⟨s⟩ := Specialization.exists_pt k z
  let T : Matrix A B ℂ := of fun i j => s.pt (.inl (i,j))
  let R : Matrix B A ℂ := of fun i j => s.pt (.inr (i,j))
  have ht : s.Mat J T := fun i j => s.var (.inl (i,j))
  have hr : s.Mat L R := fun i j => s.var (.inr (i,j))
  have hu : R*T = 1 := by
    have hh := hr.mul ht
    rw [he] at hh
    exact hh.preserve Over.one
  have hp := ht.mul hr
  obtain ⟨X,Z,d⟩ := (h.specialize hg hp).bridge hu hg ht.over hr.over
  obtain ⟨p,q⟩ := d.over hg ht.over hr.over
  exact ⟨⟨_,_,d.retract,p,q,d.project⟩,
    (((s.const_mat q).mul hp).mul (s.const_mat p)).reflect_unit d.through⟩

theorem finite_candidates (hg : Γ.over k) (a : Bundle A) :
    ∃ t : Finset (Candidate k Γ a B), ∀ J : Matrix A B ℂ, ∀ L : Matrix B A ℂ,
      ConeMap k Γ a a (J*L) → L*J = 1 → ∃ d ∈ t, IsUnit (d.R*(J*L)*d.T) := by
  let S := {M : Sq A | ConeMap k Γ a a M ∧ ∃ J : Matrix A B ℂ, ∃ L : Matrix B A ℂ, M = J*L ∧ L*J = 1}
  have cover : ∀ M ∈ S, ∃ d : Candidate k Γ a B, (d.R*M*d.T).det ≠ 0 := by
    rintro _ ⟨hm,J,L,rfl,hj⟩
    obtain ⟨d,hd⟩ := candidate_at hg hm hj
    exact ⟨d,((isUnit_iff_isUnit_det _).mp hd).ne_zero⟩
  obtain ⟨t,ht⟩ := finite_open (S := S) (c := entries)
    (f := fun d : Candidate k Γ a B => fun M => (d.R*M*d.T).det)
    (fun d => det_compress d.R d.T) cover
  refine ⟨t,fun J L h he => ?_⟩
  obtain ⟨d,hd,hu⟩ := ht (J*L) ⟨h,J,L,rfl,he⟩
  exact ⟨d,hd,(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)⟩

end Holant.Replica

import Holant.PortLibrary

/-!
# Naming individual outcomes of a partial resolution

The whole family already has labels on the matched image. After
pinning those labels, name the images of the individual projectors.
The resulting one-dimensional ports are residual and are closed
under further compression.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {ps qs rs : List Port} {M : Sq p.ι} {P : I → Sq p.ι}

def ThinList (k : Subfield ℂ) (Γ : Menu) (ps : List Port) := ∀ p ∈ ps, Thin k Γ p

theorem ThinList.keep (l : ThinList k Γ ps) (e : Extends k Γ Δ) : ThinList k Δ ps :=
  fun _ m => (l _ m).keep e

theorem ThinList.closed (l : ThinList k Γ ps) : ClosedPorts k Γ ps := by
  refine ⟨fun p m => (l p m).2,?_⟩
  intro Δ e p m M _ a b
  have s : M = 1 := full_projector (p := p) a ((l p m).1.le.trans (positive_rank a b))
  exact ⟨p,m,s.symm ▸ identity_encoding (e.identity (l p m).2)⟩

/-- The two diagrams implementing one line. Neither is assumed to be
obtainable as a vector without its output wire. -/
structure Output (k : Subfield ℂ) (Γ : Menu) (p q : Port) (M : Sq p.ι) where
  E : Matrix p.ι q.ι ℂ
  R : Matrix q.ι p.ι ℂ
  image : E * R = M
  retract : R * E = 1
  put : HasMap k Γ p.wire q.wire E
  read : HasMap k Γ q.wire p.wire R

def Output.keep (c : Output k Γ p q M) (e : Extends k Γ Δ) : Output k Δ p q M :=
  ⟨c.E,c.R,c.image,c.retract,c.put.keep e,c.read.keep e⟩

theorem Output.thin (c : Output k Γ p q M) (t : M.trace = 1) : Thin k Γ q := by
  rw [← c.image,trace_mul_comm,c.retract,trace_one] at t
  exact ⟨by unfold Port.size; exact_mod_cast t,c.retract ▸ c.read.mul c.put⟩

def Outputs (k : Subfield ℂ) (Γ : Menu) (ps : List Port) (p : Port) (P : I → Sq p.ι) :=
  ∀ i, ∃ q ∈ ps, q.size = 1 ∧ Nonempty (Output k Γ p q (P i))

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem Outputs.keep (h : Outputs k Γ ps p P) (e : Extends k Γ Δ) (s : ps ⊆ qs) :
    Outputs k Δ qs p P := by
  intro i
  obtain ⟨q,m,w,⟨c⟩⟩ := h i
  exact ⟨q,s m,w,⟨c.keep e⟩⟩

theorem install_lines (hg : Γ.over k) (h : NamedLines k Γ p.wire P) (u : PartialResolution P) :
    ∃ Δ qs, Extends k Γ Δ ∧ ThinList k Δ qs ∧ Outputs k Δ qs p P := by
  obtain ⟨_,x,g⟩ := u.expose h
  have step (i : I) {Ω} (e : Extends k Γ Ω) :
      ∃ Δ, Extends k Ω Δ ∧ ImagePort k Δ p (P i) := by
    obtain ⟨A,f,d,n,E,R,Λ,b,h₁,h₂,t,h₃,h₄⟩ :=
      supported_image e.over ((g.pin x i).keep e) (u.idempotent i) (u.nonzero i)
    exact ⟨Λ,t,port b,n,E,R,h₁,h₂,h₃,h₄⟩
  obtain ⟨Δ,e,b⟩ := finite_extensions hg (fun i Ω => ImagePort k Ω p (P i))
    (fun _ _ _ a f => a.keep f) step
  choose q _ E R h₁ h₂ put read using b
  let c (i : I) : Output k Δ p (q i) (P i) := ⟨E i,R i,h₁ i,h₂ i,put i,read i⟩
  refine ⟨Δ,Finset.univ.toList.map q,e,?_,fun i => ⟨q i,by simp,(c i |>.thin (u.trace_one i)).1,⟨c i⟩⟩⟩
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact (c i).thin (u.trace_one i)

end Holant.Tower

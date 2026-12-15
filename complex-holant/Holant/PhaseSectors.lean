import Holant.FactorTree
import Holant.WireSectors

/-!
# Naming all sector wires for the recursive call

The physical projections can be oblique. Rule 4 uses a basis over
the coefficient field on the image of each projection. Every sector
is prepared, before the graph and its labels are chosen.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}

def ImagePort (k : Subfield ℂ) (Γ : Menu) (p : Port) (M : Sq p.ι) : Prop :=
  ∃ (q : Port) (_ : Nonempty q.ι) (E : Matrix p.ι q.ι ℂ) (R : Matrix q.ι p.ι ℂ),
    E * R = M ∧ R * E = 1 ∧ HasMap k Γ p.wire q.wire E ∧ HasMap k Γ q.wire p.wire R

theorem ImagePort.keep {M} (h : ImagePort k Γ p M) (e : Extends k Γ Δ) : ImagePort k Δ p M := by
  obtain ⟨q,n,E,R,g,b,x,y⟩ := h
  exact ⟨q,n,E,R,g,b,Draw.mono e.keep x,Draw.mono e.keep y⟩

structure Prepared (k : Subfield ℂ) (Γ : Menu) (p : Port) (s : Layout.Sectors p.ι)
    (u : ∀ i, Bundle (s.V i)) : Prop where
  residual : ResidualData k Γ p.wire s
  put : ∀ i, HasMap k Γ p.wire (u i) (s.c.E i)
  read : ∀ i, HasMap k Γ (u i) p.wire (s.c.R i)

variable {s : Layout.Sectors p.ι} {u : ∀ i, Bundle (s.V i)}

theorem Prepared.keep (h : Prepared k Γ p s u) (e : Extends k Γ Δ) : Prepared k Δ p s u :=
  ⟨⟨h.residual.shown.keep e,fun f => h.residual.tests (e.trans f)⟩,
    fun i => Draw.mono e.keep (h.put i),fun i => Draw.mono e.keep (h.read i)⟩

theorem Prepared.wire (h : Prepared k Γ p s u) (i : s.I) : Has k Γ (u i) 1 := by
  rw [← s.laws.retract i]
  exact (h.read i).mul (h.put i)

theorem prepare_all (hg : Γ.over k) (h : ResidualWire k Γ p.wire) :
    ∃ (Δ : Menu) (s : Layout.Sectors p.ι) (u : ∀ i, Bundle (s.V i)), Extends k Γ Δ ∧ Prepared k Δ p s u := by
  obtain ⟨I,fi,ni,P,hp,l,g,t,r⟩ := h
  have step (i : I) {Ω} (e : Extends k Γ Ω) :
      ∃ Δ, Extends k Ω Δ ∧ ImagePort k Δ p (P i) := by
    have hi : IsIdempotentElem (P i) := by simpa [IsIdempotentElem] using l i i
    obtain ⟨A,f,d,n,E,R,Λ,b,h₁,h₂,u,h₃,h₄⟩ :=
      supported_image e.over ((hp.keep e).gate e.over i) hi (g i)
    exact ⟨Λ,u,port b,n,E,R,h₁,h₂,h₃,h₄⟩
  obtain ⟨Δ,e,b⟩ := finite_extensions hg (fun i Ω => ImagePort k Ω p (P i))
    (fun _ _ _ a f => a.keep f) step
  choose q hn E R he hr put read using b
  let V := fun i => (q i).ι
  let c : Cuts p.ι V := ⟨E,R⟩
  have hc : CutBasis P c := ⟨hr,he,fun i j h => by simpa [h] using l i j⟩
  let s : Layout.Sectors p.ι := ⟨I,V,P,c,hc,t⟩
  exact ⟨Δ,s,fun i => (q i).wire,e,⟨hp.keep e,fun f => r (e.trans f)⟩,put,read⟩

end Holant.Tower

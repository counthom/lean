import Holant.RecordLayer

/-!
# Preparing carried lines for selection at the next measurement

One-dimensional outputs still have signed types. The supported-image
rule constructs the actual two converters for every projected line.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port} {ls ms : List LineType}
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {P : I → Sq p.ι}

def oneLine (p : Port) : LineType := ⟨p,Unit,fun _ => 1⟩

theorem Thin.family (h : Thin k Γ p) :
    LineFamily k Γ (oneLine p).port.wire (oneLine p).proj := by
  refine ⟨⟨Bundle.empty,Alphabet.empty,Exposed.constant h.2⟩,?_⟩
  change Measurement.Resolution (fun _ : Unit => (1 : Sq p.ι))
  exact ⟨fun _ => Matrix.one_mul _,fun _ _ g => (g (Subsingleton.elim _ _)).elim,
    Fintype.sum_unique _,fun _ => (Matrix.rank_one).trans h.1⟩

def PreparedThin (k : Subfield ℂ) (Γ : Menu) (p : Port) : Prop :=
  ∃ (s : Layout.Sectors p.ι) (u : ∀ i, Bundle (s.V i)), Prepared k Γ p s u ∧
    ∀ i, Fintype.card (s.V i) = 1

theorem PreparedThin.keep (h : PreparedThin k Γ p) (e : Extends k Γ Δ) : PreparedThin k Δ p := by
  obtain ⟨s,u,f,t⟩ := h
  exact ⟨s,u,f.keep e,t⟩

omit [DecidableEq I] in
theorem prepare_thin (hg : Γ.over k) (h : LineFamily k Γ p.wire P) :
    ∃ Δ, Extends k Γ Δ ∧ PreparedThin k Δ p := by
  have r := h.resolution
  have step (i : I) {Ω} (e : Extends k Γ Ω) :
      ∃ Δ, Extends k Ω Δ ∧ ImagePort k Δ p (P i) := by
    obtain ⟨A,f,d,n,E,R,Λ,b,h₁,h₂,u,h₃,h₄⟩ :=
      supported_image e.over ((h.label.keep e).gate e.over i) (r.idempotent i)
        (r.partial_resolution.nonzero i)
    exact ⟨Λ,u,port b,n,E,R,h₁,h₂,h₃,h₄⟩
  obtain ⟨Δ,e,b⟩ := finite_extensions hg (fun i Ω => ImagePort k Ω p (P i))
    (fun _ _ _ a f => a.keep f) step
  choose q hn E R he hr put read using b
  let V := fun i => (q i).ι
  let c : Cuts p.ι V := ⟨E,R⟩
  have hc : CutBasis P c := ⟨hr,he,r.disjoint⟩
  let s : Layout.Sectors p.ι := ⟨I,V,P,c,hc,r.complete⟩
  refine ⟨Δ,e,s,fun i => (q i).wire,⟨⟨h.label.keep e,?_⟩,put,read⟩,?_⟩
  · intro Ω f
    change AllReversed k Ω p.wire P ∧ AllReversed k Ω (p.wire ⊙ₕ p.wire) (double P)
    refine ⟨line_tests r.trace_one,line_tests (fun i => ?_)⟩
    rw [double,trace_kronecker,r.trace_one,one_mul]
  intro i
  have a : Output k Δ p (q i) (P i) := ⟨E i,R i,he i,hr i,put i,read i⟩
  exact (a.thin (r.trace_one i)).1

end Holant.Tower

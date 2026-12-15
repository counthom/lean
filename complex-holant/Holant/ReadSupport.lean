import Holant.TargetRead
import Holant.PieceRestriction

/-! # A faithful block for a marginal and its supported pieces -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.MarginalRead
open Classical Replica Residual

variable {A D U V I : Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {d : Bundle D}
  [Fintype A] [Fintype D] [Fintype V] [DecidableEq V]
  {E : Matrix D V ℂ} {M : Sq A} {w : MarginalRead k Γ a d}

def Faithful (w : MarginalRead k Γ a d) (E : Matrix D V ℂ) (M : Sq A) : Prop :=
  IsUnit (restrictGate E (w.map M)) ∧
  ∃ (U : Type) (_ : Fintype U) (T : Matrix A U ℂ) (N : Sq U),
    Frame T ∧ M = extendBy T N ∧ ∀ X, ∃ Y, w.map (extendBy T X) = extendBy E Y

theorem faithful_direct (e : Frame E) {N : Sq V} (u : IsUnit N) :
    (direct k Γ d).Faithful E (extendBy E N) :=
  ⟨by change IsUnit (restrictGate E (extendBy E N)); rwa [e.restrict_extend],
    V,inferInstance,E,N,e,rfl,fun X => ⟨X,rfl⟩⟩

theorem faithful_cross (e : Frame E) {N : Sq (V × V)} (u : IsUnit (realigned N)) :
    (cross k Γ d).Faithful (E ⊗ₖ E) (extendBy (sandwich E) N) := by
  refine ⟨?_,V × V,inferInstance,sandwich E,N,e.sandwich_frame,rfl,fun X =>
    ⟨realigned X,extend_realigned E X⟩⟩
  change IsUnit (restrictGate _ (realigned _))
  rwa [extend_realigned,(e.kron e).restrict_extend]

variable [Fintype I] {P : I → Sq A}

theorem Faithful.compare (g : w.Faithful E M) (e : Frame E) (p : Pieces P)
    (h : SupportProjection M (∑ i, P i))
    {i : I} {c : ℂ}
    (hc : restrictGate E (w.map (P i * M)) = c • restrictGate E (w.map M)) :
    P i * M = c • M := by
  obtain ⟨_,U,_,T,N,f,m,b⟩ := g
  obtain ⟨X,hx⟩ := p.each_inside h f m i
  obtain ⟨Y,hy⟩ := b X
  have hw : w.map (P i * M) = extendBy E Y := hx ▸ hy
  obtain ⟨Z,hz⟩ := b N
  have hv : w.map M = extendBy E Z := m ▸ hz
  rw [hw,hv,e.restrict_extend,e.restrict_extend] at hc
  apply w.inj
  rw [hw,map_smul,hv,hc,extendBy,extendBy,Matrix.mul_smul,Matrix.smul_mul]

end Holant.MarginalRead

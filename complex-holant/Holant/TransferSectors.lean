import Holant.LayerTransport
import Holant.MeasurementLevelPair

/-!
# Faithful algebras and primitive central idempotents survive reduction
-/

open Matrix Module
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Δ : Menu} {v : Values Γ} {A : Type} {a : Bundle A}
  [Fintype A] [DecidableEq A] {k : Subfield ℂ}
  {H K : Submodule ℂ (Sq A)} {P Q : Sq A}

theorem Transfer.zero (t : Transfer Γ v a H K) (hv : inOrbitClosure Γ v)
    (h : Sound H) (hp : P ∈ H) (x : Carries Γ v a P 0) : P = 0 := by
  apply h _ hp
  intro X hx
  obtain ⟨Y,_,e⟩ := t.forward X hx
  rw [← (x.mul e).trace hv,Matrix.zero_mul,trace_zero]

theorem Transfer.reflect (t : Transfer Γ v a H K) (hv : inOrbitClosure Γ v)
    (h : Sound H) {R : Sq A} (hp : P ∈ H) (hr : R ∈ H)
    (x : Carries Γ v a P Q) (y : Carries Γ v a R Q) : P = R := by
  have ht := x.add (y.smul (-1))
  rw [neg_one_smul,neg_one_smul,add_neg_cancel,← sub_eq_add_neg] at ht
  exact sub_eq_zero.mp (t.zero hv h (H.sub_mem hp hr) ht)

theorem Transfer.sound (t : Transfer Γ v a H K) (hv : inOrbitClosure Γ v)
    (h : Sound H) : Sound K := by
  intro Y hy he
  obtain ⟨X,hx,e⟩ := t.backward Y hy
  have hz : X = 0 := by
    apply h X hx
    intro W hw
    obtain ⟨Z,hz,g⟩ := t.forward W hw
    rw [← (e.mul g).trace hv,he Z hz]
  rw [hz] at e
  exact e.unique .zero hv

theorem Transfer.finrank (t : Transfer Γ v a H K) (hv : inOrbitClosure Γ v)
    (h : Sound H) : Module.finrank ℂ H = Module.finrank ℂ K := by
  obtain ⟨f,hs,hf⟩ := t.linear hv
  have hi : Function.Injective f := by
    intro X Y e
    have hh := hf X
    rw [e] at hh
    exact Subtype.ext (t.reflect hv h X.property Y.property hh (hf Y))
  rw [← LinearMap.finrank_range_of_inj hi,LinearMap.range_eq_top.mpr hs,finrank_top]

variable {S T : Subalgebra ℂ (Sq A)}

theorem Transfer.sector (t : Transfer Γ v a S.toSubmodule T.toSubmodule)
    (hv : inOrbitClosure Γ v) (h : TraceFaithful S)
    (hp : Sector S P) (x : Carries Γ v a P Q) : Sector T Q := by
  have hm := t.mem hv x hp.mem
  refine ⟨hm,?_,?_,?_,?_⟩
  · intro e
    rw [e] at x
    exact hp.nonzero (t.zero hv h hp.mem x)
  · have hh := x.mul x
    rw [hp.idempotent] at hh
    exact hh.unique x hv
  · intro Y hy
    obtain ⟨X,hx,e⟩ := t.backward Y hy
    have hh := x.mul e
    rw [hp.central X hx] at hh
    exact hh.unique (e.mul x) hv
  intro Y hy hc
  obtain ⟨X,hx,e⟩ := t.backward Y hy
  have hh (W) (hw : W ∈ S) : X*W = W*X := by
    obtain ⟨Z,hz,g⟩ := t.forward W hw
    have h₀ := e.mul g
    rw [hc _ hz] at h₀
    exact t.reflect hv h (S.mul_mem hx hw) (S.mul_mem hw hx) h₀ (g.mul e)
  obtain ⟨z,hz⟩ := hp.scalar X hx hh
  have hg := x.mul e
  rw [hz] at hg
  exact ⟨z,hg.unique (x.smul z) hv⟩

theorem Transfer.algebra (t : Transfer Γ v a S.toSubmodule K) (hv : inOrbitClosure Γ v) :
    ∃ T : Subalgebra ℂ (Sq A), T.toSubmodule = K :=
  ⟨K.toSubalgebra (t.mem hv .one S.one_mem) (fun X Y hx hy =>
    t.mult hv (fun _ hx _ hy => S.mul_mem hx hy) X hx Y hy),rfl⟩

theorem Transfer.optimum (t : Transfer Γ v a S.toSubmodule T.toSubmodule)
    (hv : inOrbitClosure Γ v) (h : Optimum k Γ a S) (e : Passage k Γ Δ)
    (ht : Family k Δ a T.toSubmodule) : Optimum k Δ a T := by
  have hh : Cap k Δ a (Module.finrank ℂ S) := Cap.later h.cap e
  rw [show Module.finrank ℂ S = Module.finrank ℂ T from t.finrank hv h.faithful] at hh
  exact ⟨ht,t.sound hv h.faithful,hh⟩

end Holant.Tower

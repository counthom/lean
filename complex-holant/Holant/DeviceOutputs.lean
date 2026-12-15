import Holant.LineOutputs

/-! # Simultaneously naming the outputs of both measurements -/

open Matrix
noncomputable section
namespace Holant.Measurement.Device
open Classical Tower
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {ps qs rs : List Port} {W : Type} [Fintype W] [DecidableEq W] {w : Bundle W}

def keep (d : Device k Γ w v) (e : Extends k Γ Δ) : Device k Δ w v :=
  ⟨d.B,d.D,d.G,d.S,d.total,d.P,d.A,d.u,d.e,d.sites,d.id,
    d.labels.keep e,d.left.keep e,d.right.keep e,d.leftTest.keep e,d.rightTest.keep e,
    d.resolve,d.reverse,d.centralized⟩

structure Installed (d : Device k Γ w v) (ps : List Port) : Prop where
  aligned : Outputs k Γ ps (port (d.u ⊙ₕ d.u)) (d.S.aligned d.P d.e v)
  mixed : Outputs k Γ ps (port (ends w)) (d.S.mixed d.P)

variable {d : Device k Γ w v}

theorem Installed.keep (a : d.Installed ps) (e : Extends k Γ Δ) (s : ps ⊆ qs) :
    (d.keep e).Installed qs :=
  ⟨a.aligned.keep e s,a.mixed.keep e s⟩

theorem install (d : Device k Γ w v) (hg : Γ.over k) :
    ∃ Δ qs, ∃ t : Extends k Γ Δ, ThinList k Δ qs ∧ (d.keep t).Installed qs := by
  have g : PartialResolution (d.S.aligned d.P d.e v) :=
    (d.S.replicas (doubles d.e)).resolution (G := fun b => J → d.G b)
      (P := fun b => (d.P b).measurement v) d.resolve
  obtain ⟨Ω,xs,e,r,h⟩ := install_lines (p := port (d.u ⊙ₕ d.u)) hg d.left g
  obtain ⟨Δ,ys,t,s,a⟩ := install_lines (p := port (ends w)) e.over
    (d.right.keep e) (d.S.mixed_partial d.P)
  refine ⟨Δ,xs ++ ys,e.trans t,?_,h.keep t (by simp),?_⟩
  · intro p z
    exact (List.mem_append.mp z).elim (fun i => (r _ i).keep t) (s _)
  exact a.keep (.start t.over) (by simp)

theorem positive (d : Device k Γ w v) : 0 < Fintype.card W := by
  apply Fintype.card_pos_iff.mpr
  by_contra! h
  let b := Classical.arbitrary d.B
  have i : d.S.into b 1 = d.S.into b 0 := by ext x; exact isEmptyElim x
  exact one_ne_zero (d.S.into_injective b i)

end Holant.Measurement.Device

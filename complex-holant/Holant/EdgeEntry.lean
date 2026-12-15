import Holant.FullPairing

/-!
# Contracting the two signs at each edge

The two ends may lie at the same vertex. Reindexing by the signed
edge address handles that case without special contraction rules.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}

def Closed (R : E → Edge) (N : X → Node R) := Function.Bijective (address R N)

namespace Closed

variable (c : Closed R N)

def equiv := Equiv.ofBijective (address R N) c

def byEdge {D : E → Type} (x : ∀ p : Incidence R N, D (address R N p).1) :
    ∀ z : E × Bool, D z.1 :=
  Equiv.piCongrLeft (fun z : E × Bool => D z.1) c.equiv x

omit [Fintype E] [Fintype X] in
theorem byEdge_apply {D : E → Type} (x : ∀ p : Incidence R N, D (address R N p).1)
    (p : Incidence R N) : c.byEdge x (address R N p) = x p := by
  exact Equiv.piCongrLeft_apply_apply _ _ _ _

abbrev Domain (R : E → Edge) (e : E) := (R e).port.ι
abbrev Profiles (R : E → Edge) (N : X → Node R) :=
  ∀ p : Incidence R N, Domain R (address R N p).1 → ℂ

def profile (f : Profiles R N) :=
  c.byEdge (D := fun e => Domain R e → ℂ) f

def bonds (f : Profiles R N) :=
  ∏ e, c.profile f (e,true) ⬝ᵥ c.profile f (e,false)

theorem reindex (f : Profiles R N) (z : ∀ e, Domain R e) :
    ∏ i, ∏ j, f ⟨i,j⟩ (z ((N i).edge j)) =
      ∏ e, (c.profile f (e,true) (z e) * c.profile f (e,false) (z e)) := by
  let v (a : E × Bool) := c.profile f a (z a.1)
  have p := c.equiv.prod_comp v
  rw [Fintype.prod_sigma,Fintype.prod_prod_type] at p
  have he (i) : c.equiv i = address R N i := rfl
  simp only [v,he,profile,byEdge_apply,Fintype.prod_bool] at p
  exact p

theorem contract (f : Profiles R N) :
    (∑ z : ∀ e, Domain R e, ∏ i, ∏ j, f ⟨i,j⟩ (z ((N i).edge j))) = c.bonds f := by
  simp_rw [c.reindex]
  exact (Fintype.prod_sum fun e a => c.profile f (e,true) a * c.profile f (e,false) a).symm

theorem invariant (f h : Profiles R N) (g : Change)
    (u : ∀ p, h p = g.matrix ((large R N (address R N p).1).side (address R N p).2) *ᵥ f p) :
    c.bonds h = c.bonds f := by
  have e (z : E × Bool) : c.profile h z =
      g.matrix ((large R N z.1).side z.2) *ᵥ c.profile f z := by
    obtain ⟨p,rfl⟩ := c.surjective z
    rw [profile,profile,byEdge_apply,byEdge_apply,u]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [e,e,Bundle.side_t,Bundle.side_f,dotProduct_mulVec,← mulVec_transpose,
    mulVec_mulVec,g.cancel,one_mulVec]

end Closed
end Holant.Layout.Network

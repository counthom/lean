import Holant.FullPairing

/-!
# Lifting an arbitrary cut return from a simultaneous limit

A family of separate words can have repetitions, and new equalities
between names can appear at the limit. The replay uses the original
list throughout. A determinant survives in either direction.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Replica

variable {Γ Δ : Menu} {k : Subfield ℂ} {A : Type} {a : Bundle A} {x : A → ℂ}

theorem Draw.expand (h : ∀ t ∈ Γ, Draw k Δ t.slots t.val) (hx : Draw k Γ a x) :
    Draw k Δ a x := by
  induction hx with
  | named ht => exact h _ ht
  | scalar z hz => exact .scalar z hz
  | wire n s hu =>
    obtain ⟨t,ht,hu⟩ := hu
    exact .wire n s (live_draw (h _ ht) _ n hu)
  | scale z hz _ ih => exact .scale z hz ih
  | pair _ _ ih ik => exact .pair ih ik
  | perm he _ ih => exact .perm he ih
  | trace _ ih => exact .trace ih
  | join _ _ ih ik => exact .join ih ik

theorem Replica.Carries.det [Fintype A] [DecidableEq A] {v : Values Γ} {U V : Sq A}
    (h : Carries Γ v a U V) (hv : inOrbitClosure Γ v) : V.det = U.det := by
  obtain ⟨F,hF,rfl,e⟩ := h
  apply (PolyFn.det hF).equal (.const _ _) hv
  rintro _ ⟨g,rfl⟩
  have he := congrArg Matrix.det (g.cancel a)
  rw [det_mul,det_one] at he
  change (F (moved Γ g)).det = _
  rw [e,det_mul,det_mul,mul_comm _ (g.matrix a.dual)ᵀ.det,← mul_assoc,he,one_mul]

end Holant

namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

variable {v : Values (catalogue x)}

theorem lift_draw {A : Type} {a : Bundle A} {u : A → ℂ}
    (h : Follows (Vertex.wire (vertices R N)) x y v) (d : Draw ⊤ (catalogue y) a u) :
    Replayable ⊤ (catalogue x) v a u := by
  apply replay
  refine Draw.expand ?_ d
  intro t ht
  obtain ⟨i,rfl⟩ := mem_listed.mp ht
  obtain ⟨F,hF,_,e⟩ := h.2.2 i
  have g := hF.draw v
  rw [e] at g
  exact g

theorem ReturnAt.lift (h : Follows (Vertex.wire (vertices R N)) x y v)
    {i : X} {j : (N i).I} {s : (edgeAt N i j).I} {M}
    (m : ReturnAt y i j s M) :
    ∃ B, ReturnAt x i j s B ∧ Carries (catalogue x) v (wireAt N i j s) B M := by
  cases m with
  | cut t L l =>
    obtain ⟨F,hF,e,f⟩ := h.2.2 ⟨i,t⟩
    obtain ⟨G,hG,g⟩ := lift_draw h l
    let B : Matrix (tailPack (word R N i t) j).ι (letter R N i t j) ℂ :=
      of fun r u => G (initial (catalogue x)) (r,u)
    have a := (piece R N i t).row_replay j hF
    have b : Replay ⊤ (catalogue x)
        (word R N i t j ⊙ₕ (tailPack (word R N i t) j).slots.dual.dual)
        (fun w z => (piece R N i t).row j (F w) z.1 z.2) := by rwa [Bundle.dual_dual]
    have r := (b.join hG).carries v
    rw [e,f,g] at r
    exact ⟨_,.cut t B hG.source,r⟩

end Holant.Layout.Network

import Holant.RankPacking

/-! # Transporting all the retractions on a port with the same menu -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica
variable {Γ Δ Ω : Menu} {k : Subfield ℂ}
    {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {a : Bundle A} {b : Bundle B} {p q : Port}

variable {v : Values Γ}

omit [DecidableEq A] [DecidableEq B] in
theorem transport_rect {M : Matrix A B ℂ} (h : ConeMap k Γ a b M)
    (hv : inOrbitClosure Γ v) (r : changed Γ v ⊆ Δ) :
    ∃ N, RectCarries Γ v a b M N ∧ ConeMap k Δ a b N := by
  obtain ⟨y,⟨F,u,rfl,e⟩,t⟩ := InCone.transport h hv r
  let G (w : Values Γ) := of fun i j => F w (i,j)
  refine ⟨G v,⟨G,fun i j => u (i,j),rfl,fun g => ?_⟩,t⟩
  ext i j
  exact congrFun ((e g).trans (g.mat _ _ M)) (i,j)

omit [DecidableEq A] [DecidableEq B] in
theorem RectCarries.compose {C : Type} [Fintype C] {c : Bundle C}
    {M M' : Matrix A B ℂ} {N N' : Matrix B C ℂ}
    (h : RectCarries Γ v a b M M') (g : RectCarries Γ v b c N N') :
    RectCarries Γ v a c (M*N) (M'*N') := by
  obtain ⟨F,hF,rfl,e⟩ := h
  obtain ⟨G,hG,rfl,t⟩ := g
  refine ⟨_,hF.mul hG,rfl,fun s => ?_⟩
  simp only [e,t,Matrix.mul_assoc,← Matrix.mul_assoc (s.matrix b.dual)ᵀ (s.matrix b),
    s.cancel,Matrix.one_mul]

structure Retraction (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (B : Type)
    [Fintype B] [DecidableEq B] where
  wire : Bundle B
  T : Matrix A B ℂ
  R : Matrix B A ℂ
  left : R*T = 1
  put : ConeMap k Γ a wire T
  read : ConeMap k Γ wire a R
  ready : Has k Γ wire 1

namespace Retraction
variable (c d : Retraction k Γ a B)

def image : Sq A := c.T * c.R

def test (P : Sq A) := (c.R * P * c.T).det

omit [DecidableEq A] in
theorem hit : c.test c.image = 1 := by
  rw [test,image,← Matrix.mul_assoc,c.left,Matrix.one_mul,c.left,det_one]

omit [DecidableEq A] in
theorem formula : c.test d.image = (c.R * d.T * (d.R * c.T)).det := by
  simp only [test,image,Matrix.mul_assoc]

omit [DecidableEq A] in
theorem swap : c.test d.image = d.test c.image := by
  rw [formula,formula,det_mul_comm]

structure Moved (v : Values Γ) (c : Retraction k Γ a B) (d : Retraction k Δ a B) : Prop where
  same : d.wire = c.wire
  forward : RectCarries Γ v a c.wire c.T d.T
  reverse : RectCarries Γ v c.wire a c.R d.R

variable {c d} {c' d' : Retraction k Δ a B}

omit [DecidableEq A] in
theorem Moved.test (f : Moved v c c') (g : Moved v d d') (hv : inOrbitClosure Γ v) :
    c'.test d'.image = c.test d.image := by
  rw [formula,formula]
  exact ((f.reverse.compose g.forward).close (g.reverse.compose f.forward)).det hv

theorem move (c : Retraction k Γ a B) (e : Passage k Γ Δ) (hv : inOrbitClosure Γ v)
    (t : changed Γ v ⊆ Δ) : ∃ d : Retraction k Δ a B, Moved v c d := by
  obtain ⟨T,u,z⟩ := transport_rect c.put hv t
  obtain ⟨R,w,y⟩ := transport_rect c.read hv t
  have g := w.close u
  rw [c.left] at g
  exact ⟨⟨c.wire,T,R,g.unique .one hv,z,y,e.identity c.ready⟩,rfl,u,w⟩

end Retraction
end Holant.Tower

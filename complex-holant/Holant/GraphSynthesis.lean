import Holant.GraphResponses

/-!
# Synthesizing tensors from boundary responses

A mark records the sign and the entire coordinate function, including
the wire type. Matching these multisets implements one legal permutation
valid on all assignments. Products give disjoint unions of the marks.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}
open Measurement.Closing Measurement.Device
variable {T Y : Type}

def Realized (k : Subfield ℂ) (Γ : Menu) (m : Multiset (Mark T)) (f : T → ℂ) :=
  ∃ (A : Type) (a : Bundle A) (z : A → ℂ) (g : T → A),
    InCone k Γ a z ∧ marks a g = m ∧ ∀ t, z (g t) = f t

namespace Realized
variable {m n : Multiset (Mark T)} {f g : T → ℂ}

theorem one : Realized k Γ (0 : Multiset (Mark T)) (fun _ => 1) :=
  ⟨Unit,Bundle.empty,fun _ => 1,fun _ => (),actual (.scalar 1 k.one_mem),rfl,fun _ => rfl⟩

theorem mul (h : Realized k Γ m f) (j : Realized k Γ n g) :
    Realized k Γ (m+n) (fun t => f t * g t) := by
  obtain ⟨A,a,z,l,u,rfl,v⟩ := h
  obtain ⟨B,b,w,r,x,rfl,y⟩ := j
  exact ⟨A × B,a ⊙ₕ b,_,fun t => (l t,r t),u.pair x,rfl,
    fun t => congrArg₂ (· * ·) (v t) (y t)⟩

theorem product {I : Type} [Fintype I] (m : I → Multiset (Mark T)) (f : I → T → ℂ)
    (h : ∀ i, Realized k Γ (m i) (f i)) :
    Realized k Γ (∑ i, m i) (fun t => ∏ i, f i t) := by
  suffices ∀ s : Finset I, Realized k Γ (∑ i ∈ s, m i) (fun t => ∏ i ∈ s, f i t) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using (one (T := T) (Γ := Γ) (k := k))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

theorem present (h : Realized k Γ m f) {A : Type} {a : Bundle A} {u : T → A}
    (b : marks a u = m) : ∃ z, InCone k Γ a z ∧ ∀ t, z (u t) = f t := by
  obtain ⟨B,c,y,v,r,w,g⟩ := h
  obtain ⟨e,j,q⟩ := match_marks (w.trans b.symm)
  exact ⟨_,r.perm j,fun t => by rw [← q,Equiv.symm_apply_apply,g]⟩
end Realized

def siteMarks (G : X → Ports E) (w : T → Ends W) (i : X) :=
  ∑ j, marks (incidence W G i j) (fun t => restrictEnds G (w t) i j)

theorem Available.respond (h : Available k Γ x) (w : T → Ends W) (i : X) :
    Realized k Γ (siteMarks G w i) (fun t => tensor x i (restrictEnds G (w t) i)) := by
  obtain ⟨p,hp⟩ := h i
  exact ⟨p.ι,p.slots,_,fun t => p.place (restrictEnds G (w t) i),hp,
    p.law (fun t => restrictEnds G (w t) i),fun t => by simp⟩

theorem synthesize (w : T → Ends W) (f : X → T → ℂ)
    (h : ∀ i, Realized k Γ (siteMarks G w i) (f i)) :
    ∃ z : State W G, Available k Γ z ∧ ∀ i t, tensor z i (restrictEnds G (w t) i) = f i t := by
  let p i := Packing.choose (incidence W G i)
  choose z a b using fun i => (h i).present ((p i).law (fun t => restrictEnds G (w t) i))
  refine ⟨pack W G (fun i r => z i ((p i).place r)),?_,?_⟩
  · intro i
    rw [tensor_pack]
    exact ⟨p i,(a i).same (by intro u; simp)⟩
  rw [tensor_pack]
  exact b

end Holant.Layout.Compression

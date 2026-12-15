import Holant.Oblique
import Holant.MakeCopies

/-!
# Finite encodings of all idempotents of one dimension

Specialize the two unknown rectangular factors together. The chart
obtained at the specialized point is still valid at the original one.
Noetherianity then yields a finite subcover by determinant opens.
-/

open Matrix MvPolynomial
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Words

variable {A B I : Type} {k : Subfield ℂ} {Γ : Menu} {a : Bundle A}

namespace Specialization
variable {z : I → ℂ} {s : Specialization k z}

theorem prod [Fintype A] {f g : A → ℂ} (h : ∀ i, s.Rel (f i) (g i)) :
    s.Rel (∏ i, f i) (∏ i, g i) := by
  suffices ∀ t : Finset A, s.Rel (∏ i ∈ t, f i) (∏ i ∈ t, g i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact s.constant k.one_mem
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

theorem Mat.det [Fintype A] [DecidableEq A] {M N : Sq A} (h : s.Mat M N) :
    s.Rel M.det N.det := by
  rw [det_apply',det_apply']
  exact sum fun σ => (s.constant (intCast_mem k _)).mul (prod fun i => h (σ i) i)

theorem Mat.reflect_unit [Fintype A] [DecidableEq A] {M N : Sq A}
    (h : s.Mat M N) (hn : IsUnit N) : IsUnit M := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at hn ⊢
  intro he
  have hh := h.det
  rw [he] at hh
  exact hn (hh.unique (s.constant k.zero_mem))

end Specialization

theorem finite_open {U : Type} {D : Type*} [Finite I] {c : U → I → ℂ} {S : Set U}
    {f : D → U → ℂ} (hf : ∀ d, PolyFn c (f d)) (h : ∀ u ∈ S, ∃ d, f d u ≠ 0) :
    ∃ t : Finset D, ∀ u ∈ S, ∃ d ∈ t, f d u ≠ 0 := by
  let R (t : Finset D) := {u ∈ S | ∀ d ∈ t, f d u = 0}
  obtain ⟨_,⟨t,rfl⟩,hmax⟩ := wellFounded_gt.has_min (Set.range fun t => ideal c (R t))
    (Set.range_nonempty _)
  refine ⟨t,fun u hu => ?_⟩
  by_contra! hz
  obtain ⟨d,hd⟩ := h u hu
  obtain ⟨p,hp⟩ := hf d
  have he : ideal c (R t) = ideal c (R (insert d t)) :=
    (ideal_anti c (show R (insert d t) ⊆ R t from fun x hx =>
      ⟨hx.1,fun j hj => hx.2 _ (Finset.mem_insert_of_mem hj)⟩)).eq_of_not_lt
      (fun hh => hmax _ ⟨insert d t,rfl⟩ hh)
  have ht : p ∈ ideal c (R t) := by
    rw [he]
    exact mem_ideal.mpr fun x hx => (hp x).trans (hx.2 _ (Finset.mem_insert_self _ _))
  exact hd ((hp u).symm.trans (mem_ideal.mp ht u ⟨hu,hz⟩))

namespace Replica

structure Chart (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (B : Type) [Fintype A]
    [DecidableEq B] where
  T : Matrix A B ℂ
  R : Matrix B A ℂ
  Δ : Menu
  b : Bundle B
  e : Extends k Γ Δ
  retract : R*T = 1
  forward : HasMap k Δ a b T
  backward : HasMap k Δ b a R

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {J : Matrix A B ℂ} {L : Matrix B A ℂ}

theorem chart_at [Nonempty B] [IsAlgClosed k] (hg : Γ.over k)
    (h : ConeMap k Γ a a (J*L)) (he : L*J = 1) :
    ∃ c : Chart k Γ a B, IsUnit (c.R*(J*L)*c.T) := by
  let z : (A × B) ⊕ (B × A) → ℂ := Sum.elim (fun t => J t.1 t.2) (fun t => L t.1 t.2)
  obtain ⟨s⟩ := Specialization.exists_pt k z
  let T : Matrix A B ℂ := of fun i j => s.pt (.inl (i,j))
  let R : Matrix B A ℂ := of fun i j => s.pt (.inr (i,j))
  have ht : s.Mat J T := fun i j => s.var (.inl (i,j))
  have hr : s.Mat L R := fun i j => s.var (.inr (i,j))
  have hu : R*T = 1 := by
    have hh := hr.mul ht
    rw [he] at hh
    exact hh.preserve Over.one
  have hp := ht.mul hr
  obtain ⟨Δ,b,U,V,e,he',hv,hU,hV,_⟩ :=
    (h.specialize hg hp).oblique hu hg ht.over hr.over
  exact ⟨⟨U,V,Δ,b,e,he',hU,hV⟩,
    (((s.const_mat (hV.over e.over)).mul hp).mul (s.const_mat (hU.over e.over))).reflect_unit hv⟩

theorem finite_charts [Nonempty B] [IsAlgClosed k] (hg : Γ.over k) (a : Bundle A) :
    ∃ t : Finset (Chart k Γ a B), ∀ J : Matrix A B ℂ, ∀ L : Matrix B A ℂ,
      ConeMap k Γ a a (J*L) → L*J = 1 → ∃ c ∈ t, IsUnit (c.R*(J*L)*c.T) := by
  let S := {M : Sq A | ConeMap k Γ a a M ∧ ∃ J : Matrix A B ℂ, ∃ L : Matrix B A ℂ, M = J*L ∧ L*J = 1}
  have cover : ∀ M ∈ S, ∃ c : Chart k Γ a B, (c.R*M*c.T).det ≠ 0 := by
    rintro M ⟨hm,J,L,rfl,hj⟩
    obtain ⟨c,hc⟩ := chart_at hg hm hj
    exact ⟨c,((isUnit_iff_isUnit_det _).mp hc).ne_zero⟩
  obtain ⟨t,ht⟩ := finite_open (S := S) (c := entries)
    (f := fun c : Chart k Γ a B => fun M => (c.R*M*c.T).det)
    (fun c => det_compress c.R c.T) cover
  refine ⟨t,fun J L h he => ?_⟩
  obtain ⟨c,hc,hu⟩ := ht (J*L) ⟨h,J,L,rfl,he⟩
  exact ⟨c,hc,(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)⟩

end Replica
end Holant

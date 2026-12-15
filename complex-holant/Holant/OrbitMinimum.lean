import Holant.Minimum
import Holant.Separation

/-!
# Existence of a balanced representative

Minimize in the ordinary closure of the simultaneous orbit. Continuity
of every polynomial puts the minimizer in the algebraic closure used by
the rules. Its numerical entries may be complex. Field descent for tests
is handled separately.
-/
open Matrix MvPolynomial
open scoped InnerProductSpace
noncomputable section
namespace Holant.Replica
open Classical

variable (Γ : Menu)

abbrev TupleSpace (Γ : Menu) := EuclideanSpace ℂ (Positions Γ)

def point (g : Change) : TupleSpace Γ :=
  WithLp.toLp 2 fun i => g.apply (Γ.get i.1) i.2

def readPoint (x : TupleSpace Γ) : Values Γ := fun i j => x ⟨i,j⟩
def atPoint (x : TupleSpace Γ) := changed Γ (readPoint Γ x)

def changePoint (g : Change) (x : TupleSpace Γ) : TupleSpace Γ :=
  WithLp.toLp 2 fun i => (g.matrix (Γ.get i.1).slots *ᵥ readPoint Γ x i.1) i.2

theorem changePoint_continuous (g : Change) : Continuous (changePoint Γ g) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Positions Γ => ℂ) ⟨i.1,j⟩)

theorem change_point (g f : Change) : changePoint Γ g (point Γ f) = point Γ (g.comp f) := by
  apply congrArg (WithLp.toLp 2)
  funext i
  rw [Change.apply,Change.matrix_comp,← mulVec_mulVec]
  rfl

theorem changed_point (g : Change) : atPoint Γ (point Γ g) = g.menu Γ := by
  conv_rhs => unfold Change.menu; arg 2; rw [← List.ofFn_get Γ]
  rw [List.map_ofFn]
  rfl

theorem change_at (g : Change) (x : TupleSpace Γ) :
    atPoint Γ (changePoint Γ g x) = g.menu (atPoint Γ x) := by
  rw [atPoint,atPoint,changed,changed,Change.menu,List.map_ofFn]
  rfl

theorem radius_point (x : TupleSpace Γ) : radius (atPoint Γ x) = ‖x‖^2 := by
  rw [radius_eq,atPoint,changed,List.map_ofFn,List.sum_ofFn,EuclideanSpace.norm_sq_eq,
    Fintype.sum_sigma]
  rfl

theorem point_legal {x : TupleSpace Γ} (h : x ∈ closure (Set.range (point Γ))) :
    inOrbitClosure Γ (readPoint Γ x) := by
  intro p hp
  have hc : Continuous (fun x : TupleSpace Γ => eval (fun i => x i) p) :=
    p.continuous_eval.comp (continuous_pi fun i => PiLp.continuous_apply _ _ _)
  have he : closure (Set.range (point Γ)) ⊆ {x | eval (fun i => x i) p = 0} := by
    refine closure_minimal ?_ (isClosed_eq hc continuous_const)
    rintro _ ⟨g,rfl⟩
    let y : Values Γ := fun i => g.apply (Γ.get i)
    have hy : y ∈ orbit Γ := ⟨g,rfl⟩
    change eval (fun i : Positions Γ => y i.1 i.2) p = 0
    exact hp y hy
  exact he h

theorem orbit_minimum :
    ∃ x ∈ closure (Set.range (point Γ)), Minimum (atPoint Γ x) := by
  let S := closure (Set.range (point Γ))
  have hs : IsClosed S := isClosed_closure
  have hn : S.Nonempty := ⟨_,subset_closure (Set.mem_range_self (Change.compact 1))⟩
  obtain ⟨x,hx,he⟩ := hs.exists_infDist_eq_dist hn 0
  refine ⟨x,hx,fun g => ?_⟩
  have hu : changePoint Γ g x ∈ S := by
    have hc : Set.MapsTo (changePoint Γ g) (Set.range (point Γ)) (Set.range (point Γ)) := by
      rintro _ ⟨f,rfl⟩
      exact ⟨g.comp f,(change_point Γ g f).symm⟩
    exact hc.closure (changePoint_continuous Γ g) hx
  have ht := he.symm.trans_le (Metric.infDist_le_dist_of_mem hu)
  rw [dist_zero_left,dist_zero_left] at ht
  rw [← change_at,radius_point,radius_point]
  exact pow_le_pow_left₀ (norm_nonneg _) ht 2

theorem numerical_minimum : ∃ v : Values Γ, inOrbitClosure Γ v ∧
    Minimum (changed Γ v) ∧ BalancedList (changed Γ v) := by
  obtain ⟨x,hx,h⟩ := orbit_minimum Γ
  exact ⟨_,point_legal Γ hx,h,h.balance⟩

theorem complex_minimum :
    ∃ Δ, Reach ⊤ Γ Δ ∧ Minimum Δ ∧
      ∀ (A : Type) [Fintype A] (a : Bundle A) (X : Sq A), X ∈ operators ⊤ Δ a →
        (∀ T, Has ⊤ Δ a T → (T * X).trace = 0) → X = 0 := by
  obtain ⟨v,hv,hm,hb⟩ := numerical_minimum Γ
  exact ⟨_,(Reach.start (k := ⊤) (Λ := Γ) (fun _ _ _ => trivial)).next (.coordinates v hv) (fun _ _ _ => trivial),
    hm,fun _ _ _ _ => hb.separate⟩

end Holant.Replica

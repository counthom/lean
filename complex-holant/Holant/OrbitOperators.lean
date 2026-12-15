import Holant.Preservation
import Holant.FrameLimit

/-!
# Transporting matrix relations through a simultaneous reduction

The relation uses a polynomial on the whole menu. Its orbit law is
enough for uniqueness at every point of the orbit closure, even for
linear combinations that are unavailable as individual diagrams.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ : Menu} {v : Values Γ} {A I : Type} {a : Bundle A} [Fintype A]
  {k : Subfield ℂ} {X Y X' Y' : Sq A}

def Carries (Γ : Menu) (v : Values Γ) (a : Bundle A) (X Y : Sq A) :=
  ∃ F : Values Γ → Sq A, PolyMatrix (coords Γ) F ∧ F v = Y ∧
    ∀ g, F (moved Γ g) = g.matrix a * X * (g.matrix a.dual)ᵀ

theorem Replay.carries {F : Values Γ → A × A → ℂ}
    (h : Replay k Γ (ends a) F) (v : Values Γ) :
    Carries Γ v a (square (F (initial Γ))) (square (F v)) := by
  refine ⟨fun w => square (F w),fun i j => h.poly (i,j),rfl,fun g => ?_⟩
  have he := h.equiv g
  let M := square (F (initial Γ))
  have hm := g.mat a a.dual M
  ext i j
  exact congrFun (he.trans hm) (i,j)

theorem carried_has (h : Has k Γ a X) (v : Values Γ) :
    ∃ Y, Carries Γ v a X Y ∧ Has k (changed Γ v) a Y := by
  obtain ⟨F,hF,he⟩ := source_replay h
  have ht := hF.carries (a := a) v
  rw [he] at ht
  exact ⟨_,ht,hF.draw v⟩

namespace Carries

theorem unique (h : Carries Γ v a X Y) (g : Carries Γ v a X Y')
    (hv : inOrbitClosure Γ v) : Y = Y' := by
  obtain ⟨F,hF,rfl,e⟩ := h
  obtain ⟨G,hG,rfl,t⟩ := g
  apply hF.equal hG hv
  rintro _ ⟨s,rfl⟩
  exact (e s).trans (t s).symm

theorem add (h : Carries Γ v a X Y) (g : Carries Γ v a X' Y') :
    Carries Γ v a (X+X') (Y+Y') := by
  obtain ⟨F,hF,rfl,e⟩ := h
  obtain ⟨G,hG,rfl,t⟩ := g
  exact ⟨_,hF.add hG,rfl,fun s => by simp only [e,t,Matrix.add_mul,Matrix.mul_add]⟩

theorem smul (h : Carries Γ v a X Y) (z : ℂ) :
    Carries Γ v a (z • X) (z • Y) := by
  obtain ⟨F,hF,rfl,e⟩ := h
  exact ⟨fun w => z • F w,fun i j => (PolyFn.const _ z).mul (hF i j),rfl,
    fun s => by simp only [e,Matrix.mul_smul,Matrix.smul_mul]⟩

theorem zero : Carries Γ v a 0 0 :=
  ⟨_,.const _ _,rfl,fun _ => by simp⟩

variable [DecidableEq A]

theorem one : Carries Γ v a 1 1 :=
  ⟨_,.const _ _,rfl,fun g => by rw [Matrix.mul_one,mul_eq_one_comm.mp (g.cancel a)]⟩

theorem mul (h : Carries Γ v a X Y) (g : Carries Γ v a X' Y') :
    Carries Γ v a (X*X') (Y*Y') := by
  obtain ⟨F,hF,rfl,e⟩ := h
  obtain ⟨G,hG,rfl,t⟩ := g
  refine ⟨_,hF.mul hG,rfl,fun s => ?_⟩
  simp only [e,t,Matrix.mul_assoc,← Matrix.mul_assoc (s.matrix a.dual)ᵀ (s.matrix a),
    s.cancel,Matrix.one_mul]

theorem trace (h : Carries Γ v a X Y) (hv : inOrbitClosure Γ v) : Y.trace = X.trace := by
  obtain ⟨F,hF,rfl,e⟩ := h
  have hp : PolyFn (coords Γ) (fun w => (F w).trace) :=
    PolyFn.sum (v := fun w i => F w i i) (fun i => hF i i)
  apply hp.equal (.const _ _) hv
  rintro _ ⟨s,rfl⟩
  change (F (moved Γ s)).trace = _
  rw [e,trace_mul_comm,← Matrix.mul_assoc,s.cancel,Matrix.one_mul]

omit [DecidableEq A] in
theorem span {F G : I → Sq A} (h : ∀ i, Carries Γ v a (F i) (G i))
    (hx : X ∈ Submodule.span ℂ (Set.range F)) :
    ∃ Y ∈ Submodule.span ℂ (Set.range G), Carries Γ v a X Y := by
  induction hx using Submodule.span_induction with
  | mem _ hi =>
    obtain ⟨i,rfl⟩ := hi
    exact ⟨_,Submodule.subset_span (Set.mem_range_self _),h i⟩
  | zero => exact ⟨0,Submodule.zero_mem _,zero⟩
  | add _ _ _ _ h g =>
    obtain ⟨X,hx,he⟩ := h
    obtain ⟨Y,hy,hf⟩ := g
    exact ⟨_,Submodule.add_mem _ hx hy,he.add hf⟩
  | smul z _ _ ih =>
    obtain ⟨X,hx,he⟩ := ih
    exact ⟨_,Submodule.smul_mem _ z hx,he.smul z⟩

theorem normalized {F G : I → Sq A} (h : ∀ i, Carries Γ v a (F i) (G i))
    (hv : inOrbitClosure Γ v) (hn : Normalized F) : Normalized G := by
  obtain ⟨Y,hy,he⟩ := span h hn
  rwa [he.unique one hv] at hy

end Carries
end Holant.Replica

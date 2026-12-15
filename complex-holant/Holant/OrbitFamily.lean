import Holant.OrbitLabels

/-!
# Transport of an exposed family and of its physical testers

The labelled tensor can be recovered in a common extension. Each of its
slices was already a diagram on the reduced menu itself, so balance
can be used before adjoining the converters.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical Measurement

variable {Γ Δ : Menu} {v : Values Γ} {A I : Type} {a : Bundle A} {i j : Bundle I}
  [Fintype A] [Fintype I] [DecidableEq I] {k : Subfield ℂ} {F : I → Sq A}

theorem Pull.exposed (r : Pull k Γ v i Δ j) (hf : Exposed k Γ i a F) :
    ∃ G : I → Sq A, Exposed k Δ j a G ∧ ∀ l, Carries Γ v a (F l) (G l) := by
  obtain ⟨T,ht,t,e⟩ := r.basis
  obtain ⟨H,hH,he⟩ := source_replay hf
  let M : Matrix I (A × A) ℂ := of fun l p => F l p.1 p.2
  let N (w : Values Γ) : Matrix I (A × A) ℂ := of fun l p => H w (l,p)
  have hn : PolyMatrix (coords Γ) N := fun l p => hH.poly (l,p)
  let G (w : Values Γ) (l : I) := Matrix.of fun u s => (T w * N w) l (u,s)
  refine ⟨G v,?_,fun l => ⟨fun w => G w l,fun u s => ht.mul hn l (u,s),rfl,fun g => ?_⟩⟩
  · exact Draw.join (i := i) t ((hH.draw v).mono r.keep)
  have hm : N (moved Γ g) = g.matrix i * M * (g.matrix (ends a))ᵀ := by
    ext b p
    have h := hH.equiv g
    rw [he] at h
    exact congrFun (h.trans (g.mat _ _ M)) (b,p)
  have hc : T (moved Γ g) * N (moved Γ g) = M * (g.matrix (ends a))ᵀ := by
    rw [hm,← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.one_mul]
  ext u s
  change (T (moved Γ g) * N (moved Γ g)) l (u,s) = _
  rw [hc]
  have hw := g.mat a a.dual (F l)
  rw [Change.run_eq] at hw
  refine Eq.trans ?_ (congrFun hw (u,s))
  simp only [Matrix.mul_apply,Matrix.transpose_apply,mulVec,dotProduct,M,of_apply,ends]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem Restored.exposed (r : Restored k Γ v i Δ j) (hv : inOrbitClosure Γ v)
    (hg : Γ.over k) (hi : Alphabet k Γ i) (hf : Exposed k Γ i a F) :
    ∃ G : I → Sq A, Exposed k Δ j a G ∧ (∀ l, Carries Γ v a (F l) (G l)) ∧
      ∀ l, Has k (changed Γ v) a (G l) := by
  obtain ⟨G,hG,e⟩ := Pull.exposed (i := i) (j := j) (r true) hf
  refine ⟨G,hG,e,fun l => ?_⟩
  obtain ⟨Y,hY,t⟩ := carried_has (hf.pin (hi.copies hg) l) v
  rwa [← (e l).unique hY hv] at t

variable [DecidableEq A]

theorem reduce_family [IsAlgClosed k] [ConjField k] (hg : Γ.over k)
    (hi : Alphabet k Γ i) (hf : Exposed k Γ i a F) (hn : Normalized F) :
    ∃ (v : Values Γ) (Δ : Menu) (j : Bundle I) (G : I → Sq A),
      inOrbitClosure Γ v ∧ BalancedList (changed Γ v) ∧ Restored k Γ v i Δ j ∧
      Extends k (changed Γ v) Δ ∧ Reach k Γ Δ ∧ Alphabet k Δ j ∧ Exposed k Δ j a G ∧
      (∀ l, Carries Γ v a (F l) (G l)) ∧ Normalized G ∧
      Separates (Algebra.adjoin ℂ (Set.range G)) {T | Has k Δ a T} := by
  obtain ⟨v,hv,ho,hb⟩ := balanced_representative hg
  obtain ⟨Δ,j,t,r⟩ := restore hi hv ho
  obtain ⟨G,hG,e,d⟩ := r.exposed hv hg hi hf
  have hn' := Carries.normalized e hv hn
  refine ⟨v,Δ,j,G,hv,hb,r,t,((Reach.start hg).next (.coordinates v hv) ho).trans t.reach,
    r.alphabet hv hi,hG,e,hn',?_⟩
  intro X hx hX
  exact hb.separates d hn' X hx (fun T ht => hX T (HasMap.keep ht t))

end Holant.Replica

import Holant.FiniteDomain
import Holant.SingletonMoves

/-!
# Unconditional cases of the finite-domain theorem

A one-element input domain or a set of nullary signatures forces
every output table to have a single index. This also covers the
empty signature set on any domain.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Replica Tower

variable {Γ : Menu} {k : Subfield ℂ}

theorem Menu.OneState.no_rank_obstruction (h : Γ.OneState) : ¬RankObstruction k Γ := by
  rintro ⟨A,B,f,a,b,H,r,_,gt⟩
  have s : Subsingleton ((A × B) × (A × B)) :=
    r.reach.one_state h _ List.mem_cons_self
  have : Subsingleton B := OneState.second
    (OneState.first s (a.nonempty.some,b.nonempty.some)) a.nonempty.some
  exact gt.not_ge ((rank_le_card_width _).trans (Fintype.card_le_one_iff_subsingleton.mpr
    inferInstance))

variable {I X E : Type} [Fintype I] [Nonempty I] [DecidableEq I] (F : Finset (Signature I))

omit [DecidableEq I] in
theorem Signature.one_state (h : Subsingleton I ∨ ∀ f ∈ F, f.arity = 0) :
    (Signature.initial F).OneState := by
  intro t ht
  obtain ⟨f,m,j⟩ := List.mem_flatMap.mp ht
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp j
  change Subsingleton (Tuple I f.arity)
  rcases h with p | a
  · exact OneState.tuple _
  rw [a f (Finset.mem_toList.mp m)]
  change Subsingleton Unit
  infer_instance

theorem scalar_signatures (h : Subsingleton I ∨ ∀ f ∈ F, f.arity = 0) :
    let k := Signature.coefficients F
    let Γ := Signature.initial F
    ¬RankObstruction k Γ ∧ FinalBlocks k Γ ∧ FinalTriangles k Γ ∧
      UniformExecution k F ∧ UniformEvaluation k F := by
  have a := (Signature.one_state F h).no_rank_obstruction (k := Signature.coefficients F)
  obtain ⟨b,t,u⟩ := finite_domain_holant F
  exact ⟨a,b.mp a,t.mp a,u a⟩

theorem one_state_program [Subsingleton I] :
    ∃ (Γ : Menu) (ps : List Tower.Port)
      (p : UniformProgram (Signature.coefficients F) Γ ps [] 0),
      ps.length ≤ 1 ∧ ∀ {X E : Type} [Fintype X] [Fintype E] (H : Instance F X E), H.Uniform p := by
  obtain ⟨Γ,ps,d,p,_,_,_,n,t,w,_,_,y⟩ := (scalar_signatures F (.inl inferInstance)).2.2.2.1
  have c : Fintype.card I = 1 := Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary _,fun _ =>
    Subsingleton.elim _ _⟩
  have v : d = 0 := by
    have z := t.trans w
    rw [c] at z
    simpa [depthBound,rankCost,Diagram.units] using z
  subst d
  refine ⟨Γ,ps,p,n.trans_eq ?_,y⟩
  change allowance (Fintype.card I) = 1
  rw [c]
  simp [allowance,rankCost]

omit [Nonempty I] [DecidableEq I] in
theorem Instance.one_state_value [Fintype X] [Fintype E] [Subsingleton I]
    (H : Instance F X E) (i : I) :
    H.value = ∏ x, (H.label x).val.value (tupleEquiv I _ (fun _ => i)) := by
  rw [Instance.value,Fintype.sum_eq_single (fun _ => i)]
  exact fun z ne => (ne (Subsingleton.elim _ _)).elim

end Holant

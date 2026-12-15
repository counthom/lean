import Holant.Factorization

/-!
# Each legal split provides a joint factorization
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Unfold

variable {Γ Δ : Menu} {A I : Type} {a : Bundle A} [Fintype A] [DecidableEq A]
  [Fintype I] {k : Subfield ℂ} {B : Subalgebra ℂ (Sq A)}

def fiber (D : I → Type) (i : I) : Sq (Σ i, D i) :=
  diagonal fun u => if u.1 = i then 1 else 0

theorem fiber_partition (D : I → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    : Partition (fiber D) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [fiber,fiber,diagonal_mul_diagonal]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      congr 1
      funext x
      split <;> simp
    rw [ite_eq_right h]
    ext x y
    by_cases g : x.1 = i
    · simp [diagonal_apply,g,h]
    simp [diagonal_apply,g]
  · intro i he
    obtain ⟨x⟩ := (inferInstance : Nonempty (D i))
    have ht := congrArg (fun M => M ⟨i,x⟩ ⟨i,x⟩) he
    simp [fiber] at ht
  ext x y
  by_cases e : x = y
  · subst y
    simp [fiber,Matrix.sum_apply]
  simp [fiber,Matrix.sum_apply,one_apply,e]

omit [DecidableEq A] in
theorem Partition.transport {P : I → Sq A} {d e : DecidableEq A}
    (h : @Partition A I _ _ d P) : @Partition A I _ _ e P := by
  cases Subsingleton.elim d e
  exact h

structure Port where
  ι : Type
  [fin : Fintype ι]
  [eq : DecidableEq ι]
  wire : Bundle ι

attribute [instance] Port.fin Port.eq

abbrev port (a : Bundle A) : Port := ⟨A,a⟩

abbrev Port.size (p : Port) := Fintype.card p.ι

theorem factors {d : MatrixSystem B} (s : Split k Γ a d) (hu : Fintype.card (Left d.parts) <
    Fintype.card A) (hw : Fintype.card (Right d.parts) < Fintype.card A) :
    ∃ (Δ : Menu) (b c : Port), Extends k Γ Δ ∧ b.size < Fintype.card A ∧
      c.size < Fintype.card A ∧ Factorization k Δ a b.wire c.wire := by
  let : Nonempty d.X := s.ne
  let : Nonempty (Left d.parts) := left_ne d.parts
  let : Nonempty (Right d.parts) := right_ne d.parts
  let : ∀ i, Nonempty (d.parts.W i) := d.parts.neW
  let u := Bundle.atom (Left d.parts) s.i true
  let w := Bundle.atom (Right d.parts) s.j true
  let Δ := s.code.names a s.n s.i s.j ++ s.prior
  have t := s.labels.keep s.legal
  refine ⟨Δ,port u,port w,s.extension.trans s.legal,hu,hw,
    d.X,inferInstance,inferInstance,label d.X s.n,pl d.parts,pr d.parts,s.code.pack,s.code.unpack,
    t.alphabet,?_,?_,(fiber_partition d.parts.U).transport,(fiber_partition d.parts.W).transport,?_,?_,?_,s.code.image⟩
  · exact Draw.named (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  · exact Draw.named (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  · exact Draw.named (List.mem_append.mpr (Or.inl List.mem_cons_self))
  · exact Draw.named (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
  rw [s.code.retract]
  ext
  simp [one_apply]

theorem Splittable.factors (h : Splittable k Γ a) :
    ∃ (Δ : Menu) (b c : Port), Extends k Γ Δ ∧ b.size < Fintype.card A ∧
      c.size < Fintype.card A ∧ Factorization k Δ a b.wire c.wire := by
  obtain ⟨B,d,⟨s⟩,u,w⟩ := h
  exact Tower.factors s u w

end Holant.Tower

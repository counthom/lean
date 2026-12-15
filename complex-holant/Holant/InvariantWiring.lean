import Holant.SignedAction

/-!
# The unitary invariant tensor theorem for actual typed diagrams

The conclusion is membership in the complex linear diagram span. The
identity wires used in the proof have to occur in the given menu.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical

variable {A B C I : Type} {a : Bundle A} {b : Bundle B}
  {Γ : Menu} {k : Subfield ℂ} {x : A → ℂ} {y : B → ℂ}

def Live (Γ : Menu) (a : Bundle A) : Prop := ∀ I n, a.uses I n → Γ.uses I n

theorem Live.named (h : tab a x ∈ Γ) : Live Γ a := fun _ _ he => ⟨_,h,he⟩

theorem Live.left (h : Live Γ (a ⊙ₕ b)) : Live Γ a := fun _ _ he => h _ _ (Or.inl he)

theorem Live.right (h : Live Γ (a ⊙ₕ b)) : Live Γ b := fun _ _ he => h _ _ (Or.inr he)

theorem Live.pair (h : Live Γ a) (g : Live Γ b) : Live Γ (a ⊙ₕ b) :=
  fun _ _ he => Or.elim he (h _ _) (g _ _)

theorem uses_dual (I : Type) (n) (a : Bundle A) : a.dual.uses I n ↔ a.uses I n := by
  induction a <;> simp_all [Bundle.dual,Bundle.uses]

theorem Live.dual (h : Live Γ a) : Live Γ a.dual :=
  fun _ _ he => h _ _ ((uses_dual _ _ _).mp he)

theorem perm_uses {e : A ≃ B} (p : a.Perm b e) (I : Type) (n) :
    a.uses I n ↔ b.uses I n := by
  induction p <;> simp_all [Bundle.uses,or_assoc,or_comm]

theorem Live.perm {e : A ≃ B} (h : Live Γ a) (p : a.Perm b e) : Live Γ b :=
  fun _ _ he => h _ _ ((perm_uses p _ _).mpr he)

theorem Live.wires (h : Live Γ a) : Has k Γ a 1 := by
  induction a with
  | empty =>
    have hd := Draw.pair (Draw.scalar (Γ := Γ) 1 k.one_mem) (Draw.scalar 1 k.one_mem)
    simpa [Has,HasMap,Bundle.dual,one_apply] using hd
  | @atom I n s _ _ =>
    exact .wire n s (h I n ⟨rfl,rfl⟩)
  | pair a b ha hb =>
    have hd := Draw.tensorMap (ha h.left) (hb h.right)
    unfold Matrix.kronecker at hd
    rw [one_kronecker_one] at hd
    convert hd using 1
    ext
    simp [one_apply]

def Space (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) :=
  Submodule.span ℂ {x | Draw k Γ a x}

theorem mem_space (h : Draw k Γ a x) : x ∈ Space k Γ a := Submodule.subset_span h

theorem Space.perm {e : A ≃ B} (p : a.Perm b e) (h : x ∈ Space k Γ a) :
    (fun j => x (e.symm j)) ∈ Space k Γ b := by
  induction h using Submodule.span_induction with
  | mem _ h => exact mem_space (.perm p h)
  | zero => exact (Space k Γ b).zero_mem
  | add _ _ _ _ hx hy => exact (Space k Γ b).add_mem hx hy
  | smul z _ _ hx => exact (Space k Γ b).smul_mem z hx

theorem Wiring.space (hb : Live Γ b) {M : Matrix A B ℂ} (h : M ∈ Wiring a b) :
    (fun z => M z.1 z.2) ∈ Space k Γ (a ⊙ₕ b.dual) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    have d := Draw.perm (he.prod (.refl b.dual)) (hb.wires (k := k))
    apply mem_space
    convert d using 1
    funext z
    simp [incidence,one_apply,Equiv.symm_apply_eq]
  | zero => exact (Space k Γ _).zero_mem
  | add _ _ _ _ hx hy => exact (Space k Γ _).add_mem hx hy
  | smul z _ _ hx => exact (Space k Γ _).smul_mem z hx

theorem sort_signs (a : Bundle A) :
    ∃ (B C : Type) (b : Bundle B) (c : Bundle C) (e : A ≃ B × C),
      Plain b ∧ Plain c ∧ a.Perm (b ⊙ₕ c.dual) e := by
  induction a with
  | empty => exact ⟨_,_,.empty,.empty,_,trivial,trivial,(Bundle.Perm.unit _).symm⟩
  | @atom I n s _ _ =>
    cases s
    · exact ⟨_,_,.empty,.atom I n true,_,trivial,rfl,
        (Bundle.Perm.unit _).symm.trans (.comm _ _)⟩
    · exact ⟨_,_,.atom I n true,.empty,_,rfl,trivial,(Bundle.Perm.unit _).symm⟩
  | pair a b ha hb =>
    obtain ⟨_,_,u,v,_,hu,hv,he⟩ := ha
    obtain ⟨_,_,w,t,_,hw,ht,hf⟩ := hb
    have hg := (Bundle.Perm.assoc u v.dual (w ⊙ₕ t.dual)).trans
      ((Bundle.Perm.prod (.refl u) (((Bundle.Perm.assoc v.dual w t.dual).symm.trans
        (.prod (.comm v.dual w) (.refl t.dual))).trans (.assoc w v.dual t.dual))).trans
        (.symm (.assoc u w (v.dual ⊙ₕ t.dual))))
    exact ⟨_,_,u ⊙ₕ w,v ⊙ₕ t,_,⟨hu,hw⟩,⟨hv,ht⟩,(he.prod hf).trans hg⟩

theorem Fixed.diagram [inst : Fintype A] (h : Fixed a x) (hl : Live Γ a) :
    x ∈ Space k Γ a := by
  obtain ⟨B,C,b,c,e,hb,hc,p⟩ := sort_signs a
  let := @Fintype.ofFinite B b.finite
  let := @Fintype.ofFinite C c.finite
  let T : Matrix B C ℂ := Matrix.of fun i j => x (e.symm (i,j))
  have g : Intertwines b c T := Fixed.intertwines hb hc (h.perm p)
  have hc' : Live Γ c := by simpa using (hl.perm p).right.dual
  have hw := Wiring.space (k := k) hc' (g.wiring hb hc)
  have hu := Space.perm p.symm hw
  simpa [T] using hu

end Holant.Replica

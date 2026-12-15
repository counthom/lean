import Holant.LoopTags

/-!
# An adjoint-stable representative for the two-loop invariant

The spectrum of every scalar multiple is preserved. This permits a
uniform exponent determined solely by the original finite menu.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical Interaction

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {a : Bundle A} {b : Bundle B} {k : Subfield ℂ} {Γ Δ : Menu} {M : Sq (A × B)}

theorem Change_similar (g : Change) (a : Bundle A) (b : Bundle B) (X : Sq (A × B)) :
    Similar X (square (g.run (ends (a ⊙ₕ b)) (flat X))) := by
  refine ⟨_,_,_,_,g.cancel a,g.cancel b,?_⟩
  have he := g.mat (a ⊙ₕ b) (a ⊙ₕ b).dual X
  rw [Bundle.dual_pair] at he
  change square (g.run ((a ⊙ₕ b) ⊙ₕ (a.dual ⊙ₕ b.dual))
    (fun z => X z.1 z.2)) = _
  rw [he,Change.matrix,Change.matrix]
  rfl

theorem loop_replay (h : Has k Γ (a ⊙ₕ b) M) {v : Values Γ} (hv : inOrbitClosure Γ v) :
    ∃ Y, Has k (changed Γ v) (a ⊙ₕ b) Y ∧ Same M Y := by
  obtain ⟨F,hF,he⟩ := source_replay h
  let G (x : Values Γ) := square (F x)
  refine ⟨G v,hF.draw v,closure_same (F := G) (c := coords Γ)
    (fun i => hF.poly i) hv ?_⟩
  rintro _ ⟨g,rfl⟩
  change Similar M (square (F (moved Γ g)))
  rw [hF.equiv,he]
  exact Change_similar g a b M

variable [IsAlgClosed k] [ConjField k]

theorem loop_min (hg : Γ.over k) (h : Has k Γ (a ⊙ₕ b) M) :
    ∃ (Δ : Menu) (u : Bundle A) (v : Bundle B) (Y : Sq (A × B)),
      Reach k Γ Δ ∧ StableCones k Δ ∧ Has k Δ (u ⊙ₕ v) Y ∧ Same M Y := by
  have : Nonempty A := a.nonempty
  have : Nonempty B := b.nonempty
  obtain ⟨u,v,r,ht⟩ := retag_pair hg h
  obtain ⟨w,hw,e,_,_,hs⟩ := ht.representative r.over
  have hh : Has k [arrow (u ⊙ₕ v) (u ⊙ₕ v) M] (u ⊙ₕ v) M := .named List.mem_cons_self
  obtain ⟨Y,hy,he⟩ := loop_replay hh hw
  exact ⟨_,u,v,Y,r.trans e,hs,hy,he⟩

end Holant.Replica

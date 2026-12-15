import Holant.Specialize
import Holant.Labels

/-!
# Unfolding over the chosen coefficient field

The two converters satisfy polynomial equations over the field of the
sector controls and the conditional exchange. Specialize them together.
The matrix units used in the existence proof may be arbitrary complex
matrices.
-/
open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical

variable {k : Subfield ℂ} {I A B C D : Type}

theorem Over.kron {M : Matrix A B ℂ} {N : Matrix C D ℂ} (h : Over k M) (g : Over k N) :
    Over k (M ⊗ₖ N) := fun i j => k.mul_mem (h i.1 j.1) (g i.2 j.2)

theorem Over.sum [Fintype I] {F : I → Matrix A B ℂ} (h : ∀ i, Over k (F i)) :
    Over k (∑ i, F i) := by
  intro a b
  rw [Matrix.sum_apply]
  exact k.sum_mem fun i _ => h i a b

theorem Over.scale {M : Matrix A B ℂ} (h : Over k M) {c : ℂ} (hc : c ∈ k) :
    Over k (c • M) := fun i j => k.mul_mem hc (h i j)

theorem Over.agreement [Fintype I] {q : I → Sq A} (h : ∀ i, Over k (q i)) :
    Over k (agreement q) := Over.sum fun i => (h i).kron (h i)

namespace Unfold
variable (d : Parts I)
theorem over_pl (i : I) : Over k (pl d i) := by
  intro j l
  simp only [pl,diagonal_apply]
  split_ifs <;> simp

theorem over_pr (i : I) : Over k (pr d i) := by
  intro j l
  simp only [pr,diagonal_apply]
  split_ifs <;> simp

theorem over_exchange : Over k (exchange d) := by
  intro i j
  simp only [exchange,of_apply]
  split <;> simp

variable [Fintype A] [Fintype I] {q : I → Sq A} {d} (e : Code d q)
theorem Code.descend [IsAlgClosed k] (hq : ∀ i, Over k (q i)) (he : Over k e.conditional) :
    ∃ b : Code d q, Over k b.pack ∧ Over k b.unpack ∧ b.conditional = e.conditional := by
  let z : (A × Both d) ⊕ (Both d × A) → ℂ :=
    Sum.elim (fun p => e.pack p.1 p.2) (fun p => e.unpack p.1 p.2)
  obtain ⟨s⟩ := Specialization.exists_pt k z
  let J := Matrix.of fun i j => (s.pt (.inl (i,j)) : ℂ)
  let L := Matrix.of fun i j => (s.pt (.inr (i,j)) : ℂ)
  have hj : s.Mat e.pack J := fun i j => s.var (.inl (i,j))
  have hl : s.Mat e.unpack L := fun i j => s.var (.inr (i,j))
  have hjl : J * L = 1 := by
    have h := hj.mul hl
    rw [e.retract] at h
    exact h.preserve Over.one
  have hlj : L * J = ∑ i, pl d i ⊗ₖ pr d i := by
    have h := hl.mul hj
    rw [e.image] at h
    exact h.preserve (Over.sum fun i => (over_pl d i).kron (over_pr d i))
  have hs (i : I) : J * (pl d i ⊗ₖ pr d i) * L = q i := by
    have h := (hj.mul (s.const_mat ((over_pl d i).kron (over_pr d i)))).mul hl
    rw [e.respects] at h
    exact h.preserve (hq i)
  exact ⟨⟨J,L,hjl,hlj,hs⟩,hj.over,hl.over,
    (((hj.kron hj).mul (s.const_mat (over_exchange d))).mul (hl.kron hl)).preserve he⟩

variable [Nonempty I]
theorem Code.over (a : Bundle A) (n i j : ℕ) (hj : Over k e.pack) (hl : Over k e.unpack) :
    (e.names a n i j).over k := by
  intro t ht
  simp only [Code.names,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun _ => hj _ _
  · exact fun _ => hl _ _
  · exact fun _ => over_pl d _ _ _
  · exact fun _ => over_pr d _ _ _
  · exact fun _ => Over.agreement (k := k) (over_pl d) _ _
  · exact fun _ => Over.agreement (k := k) (over_pr d) _ _

end Unfold
end Holant

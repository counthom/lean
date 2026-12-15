import Holant.Words
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Semisimplicity of an exposed algebra and its abstract simple blocks
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical Measurement

variable {A I : Type} [Fintype A] [DecidableEq A] {S : Subalgebra ℂ (Sq A)}

/-- On the given faithful matrix representation the trace radical
contains the Jacobson radical. -/
theorem TraceFaithful.semisimple (h : TraceFaithful S) : IsSemisimpleRing S := by
  let _ : IsArtinianRing S := IsArtinianRing.of_finite ℂ S
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply le_bot_iff.mp
  intro X hx
  apply Ideal.mem_bot.mpr
  apply Subtype.ext
  apply h _ X.property
  intro Y hy
  have hn : IsNilpotent (X * (⟨Y,hy⟩ : S)) := by
    obtain ⟨n,hn⟩ := IsSemiprimaryRing.isNilpotent (R := S)
    have he := Ideal.pow_mem_pow (Ideal.mul_mem_right (⟨Y,hy⟩ : S) (Ring.jacobson S) hx) n
    rw [hn] at he
    exact ⟨n,Ideal.mem_bot.mp he⟩
  exact (Matrix.isNilpotent_trace_of_isNilpotent (hn.map S.val)).eq_zero

theorem TraceFaithful.blocks (h : TraceFaithful S) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (S ≃ₐ[ℂ] ∀ i, Sq (Fin (d i))) := by
  have := h.semisimple
  exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ S

theorem Measurement.Exposed.semisimple [Fintype I] {F : I → Sq A}
    {a : Bundle A} {i : Bundle I} {k : Subfield ℂ} {Γ : Menu}
    [IsAlgClosed k] [ConjField k] (h : Exposed k Γ i a F)
    (hg : Γ.over k) (hi : Alphabet k Γ i) (hq : NoQ k Γ) (hn : Normalized F)
    (e : Separates (Algebra.adjoin ℂ (Set.range F)) {T | Has k Γ a T}) :
    let S := Algebra.adjoin ℂ (Set.range F)
    IsSemisimpleRing S ∧ TraceFaithful S ∧
      ∃ (Δ : Menu) (P : Sq (A × A)), Extends k Γ Δ ∧ TraceProjection S P ∧ Has k Δ (ends a) P := by
  obtain ⟨hf,P,hp,g⟩ := h.algebra hg hi hq hn e
  obtain ⟨Δ,r,d⟩ := g.realize hg
  exact ⟨hf.semisimple,hf,Δ,P,r,hp,d⟩

end Holant

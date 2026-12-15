import Holant.TiedParallel

/-! # Tied copies of an actual drawing -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica
variable {A B I K : Type} [Fintype K] {r : Scheme K} {Γ Δ : Menu}
    {a : Bundle A} {b : Bundle B} {x : A → ℂ} {y : B → ℂ}
    {i : Bundle I}

theorem Parallel.trace [Fintype I] {v : A × I × I → ℂ}
    (h : Parallel r Δ (a ⊙ₕ i ⊙ₕ i.dual) v) :
    Parallel r Δ a (fun z => ∑ j, v (z,j,j)) := by
  let q := choose r i
  intro p
  apply Draw.without_change (.trace (i := q.slots) (h (both p (both q (dual q)))))
  intro z
  change (∑ w, ∏ t, v (p.place.symm z t,q.place.symm w t,q.place.symm w t)) =
    ∏ t, ∑ j, v (p.place.symm z t,j,j)
  rw [Fintype.prod_sum (fun t j => v (p.place.symm z t,j,j))]
  exact Fintype.sum_equiv q.place.symm _ _ fun _ => rfl

theorem Parallel.join [Fintype I] {v : A × I → ℂ} {w : I × B → ℂ}
    (h : Parallel r Δ (a ⊙ₕ i.dual) v) (g : Parallel r Δ (i ⊙ₕ b) w) :
    Parallel r Δ (a ⊙ₕ b) (fun z => ∑ j, v (z.1,j) * w (j,z.2)) := by
  let p := choose r a
  let q := choose r i
  let d := choose r b
  apply parallel_of (both p d) (.join (i := q.slots) (h (both p (dual q))) (g (both q d)))
  intro z
  let u := fun t => (z t).1
  let y := fun t => (z t).2
  change (∑ m, (∏ t, v (p.place.symm (p.place u) t,q.place.symm m t)) *
    (∏ t, w (q.place.symm m t,d.place.symm (d.place y) t))) =
    ∏ t, ∑ j, v (u t,j) * w (j,y t)
  rw [Fintype.prod_sum (fun t j => v (u t,j) * w (j,y t))]
  simp only [Equiv.symm_apply_apply,Finset.prod_mul_distrib]
  exact Fintype.sum_equiv q.place.symm _ _ fun _ => rfl

def Names (r : Scheme K) (Γ Δ : Menu) :=
  ∀ c ∈ Γ, Parallel r Δ c.slots c.val

theorem Names.live (h : Names r Γ Δ) (s : Site) (l : Γ.uses s.ι s.name) :
    Live Δ (r s).slots := by
  obtain ⟨c,k,j⟩ := l
  exact (h c k).live s j

theorem Names.draw (h : Names r Γ Δ) (d : Draw ⊤ Γ a x) : Parallel r Δ a x := by
  induction d with
  | named l => exact h _ l
  | scalar c _ => exact scalar r Δ c
  | @wire J _ _ _ n s u =>
    have t := h.live ⟨J,n⟩ u
    apply wire (atom r ⟨J,n⟩ s)
    cases s
    · exact t.dual
    exact t
  | scale c _ _ ih => exact ih.scale c
  | pair _ _ ih ik => exact ih.pair ik
  | perm p _ ih => exact ih.permute p
  | trace _ ih => exact ih.trace
  | join _ _ ih ik => exact ih.join ik

end Holant.Layout.Tied

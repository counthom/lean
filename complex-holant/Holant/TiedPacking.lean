import Holant.TiedFamily

/-! # Tied tensor powers in any grouping of the output wires -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica
variable {A B I K : Type} [Fintype K] {r : Scheme K} {Γ Δ : Menu}
    {a : Bundle A} {b : Bundle B} {x : A → ℂ} {y : B → ℂ}

def tensor (p : Pack r a) (x : A → ℂ) (z : p.ι) := ∏ i, x (p.place.symm z i)

def Parallel (r : Scheme K) (Δ : Menu) (a : Bundle A) (x : A → ℂ) :=
  ∀ p : Pack r a, Draw ⊤ Δ p.slots (tensor p x)

theorem parallel_of (p : Pack r a) {f : p.ι → ℂ} (h : Draw ⊤ Δ p.slots f)
    (u : ∀ z, f (p.place z) = ∏ i, x (z i)) : Parallel r Δ a x := by
  intro q
  apply Draw.without_change (.perm (p.change q) h)
  intro z
  exact u (q.place.symm z)

theorem Parallel.live (h : Parallel r Δ a x) (s : Site)
    (u : a.uses s.ι s.name) : Live Δ (r s).slots :=
  uses s (fun p => live_draw (h p)) u

end Holant.Layout.Tied

import Holant.TiedPacking

/-! # Tensor powers of names, wires and structural permutations -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica
variable {A B I K : Type} [Fintype K] {r : Scheme K} {Γ Δ : Menu}
    {a : Bundle A} {b : Bundle B} {x : A → ℂ} {y : B → ℂ}

theorem scalar (r : Scheme K) (Δ : Menu) (c : ℂ) :
    Parallel r Δ Bundle.empty (fun _ => c) := by
  let p := trivialPack r
  exact parallel_of p (.scalar (∏ _ : K, c) trivial) (fun _ => rfl)

theorem Parallel.scale (h : Parallel r Δ a x) (c : ℂ) :
    Parallel r Δ a (fun i => c * x i) := by
  intro p
  apply Draw.without_change (.scale (k := ⊤) (∏ _ : K, c) trivial (h p))
  intro z
  exact (Finset.prod_mul_distrib).symm

theorem Parallel.pair (h : Parallel r Δ a x) (l : Parallel r Δ b y) :
    Parallel r Δ (a ⊙ₕ b) (fun z => x z.1 * y z.2) := by
  let p := choose r a
  let q := choose r b
  apply parallel_of (both p q) (.pair (h p) (l q))
  intro z
  change tensor p x (p.place fun i => (z i).1) * tensor q y (q.place fun i => (z i).2) = _
  simp only [tensor,Equiv.symm_apply_apply,Finset.prod_mul_distrib]

theorem Parallel.permute {e : A ≃ B} (h : Parallel r Δ a x) (u : a.Perm b e) :
    Parallel r Δ b (fun j => x (e.symm j)) := by
  let p := choose r a
  let q : Pack r b :=
    { ι := p.ι
      slots := p.slots
      place := (Equiv.arrowCongr (Equiv.refl K) e.symm).trans p.place
      law := by
        intro X f
        refine (p.law (fun z i => e.symm (f z i))).trans ?_
        exact congrArg (fun z => z.bind (replace r))
          (Layout.perm u.symm (fun z : X × K => f z.1 z.2)) }
  apply parallel_of q (f := tensor p x) (h p)
  intro z
  change tensor p x (p.place fun i => e.symm (z i)) = _
  rw [tensor,Equiv.symm_apply_apply]

theorem wire [DecidableEq A] (p : Pack r a) (l : Live Δ p.slots) :
    Parallel r Δ (a ⊙ₕ a.dual) (fun i => (1 : Sq A) i.1 i.2) := by
  apply parallel_of (both p (dual p)) (f := fun z => (1 : Sq p.ι) z.1 z.2)
    l.wires
  intro z
  let u := fun i => (z i).1
  let v := fun i => (z i).2
  change (1 : Sq p.ι) (p.place u) (p.place v) = ∏ i, (1 : Sq A) (u i) (v i)
  by_cases e : u = v
  · simp only [one_apply, e, ite_eq_left,Finset.prod_const_one]
  obtain ⟨i,n⟩ := not_forall.mp (mt funext e)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [one_apply,ite_eq_right n]),
    one_apply,ite_eq_right (fun q => e (p.place.injective q))]

end Holant.Layout.Tied

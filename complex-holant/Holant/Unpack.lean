import Holant.SheetMoves

/-!
# Unpacking a grouped drawing

A sum over the label of a grouped wire is the product of the individual
sums. This is the step that forces identical diagrams on all sheets.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ : Menu} {A B I : Type} {a : Bundle A} {b : Bundle B} {m : ℕ}
  {x : A → ℂ} {k : Subfield ℂ} {p : View m A} {q : View m B}
  {r : View m I}

section
variable [Fintype I]

theorem product_sums [Fintype r.ι] (hr : Function.Bijective r.read)
    (f : Fin m → r.ι → ℂ) (z : ℂ) :
    (∑ i, z * ∏ j, f j (r.read i j)) = z * ∏ j, ∑ l, f j l := by
  rw [← Finset.mul_sum,Fintype.prod_sum f]
  exact congrArg (z * ·) (Fintype.sum_equiv (Equiv.ofBijective _ hr) _ _ (fun _ => rfl))

theorem Pure.trace {v : A × I × I → ℂ} (h : Pure k Γ (p.pair (r.pair r.dual)) v)
    (hr : Function.Bijective r.read) :
    Pure k Γ p (fun i => ∑ j, v (i,j,j)) := by
  let := @Fintype.ofFinite _ r.slots.finite
  obtain ⟨u,z,hu,hv⟩ := h
  refine ⟨_,z,.trace (i := r.slots) hu,fun i => ?_⟩
  simp only [hv]
  exact product_sums (r := r) hr (fun j l => u (p.read i j,l,l)) z

theorem Pure.join {v : A × I → ℂ} {w : I × B → ℂ}
    (h : Pure k Γ (p.pair r.dual) v) (g : Pure k Γ (r.pair q) w)
    (hr : Function.Bijective r.read) :
    Pure k Γ (p.pair q) (fun i => ∑ j, v (i.1,j) * w (j,i.2)) := by
  let := @Fintype.ofFinite _ r.slots.finite
  obtain ⟨u,z,hu,hv⟩ := h
  obtain ⟨t,c,ht,hw⟩ := g
  refine ⟨_,z*c,.join (i := r.slots) hu ht,fun i => ?_⟩
  refine Eq.trans ?_ (product_sums (r := r) hr
    (fun j l => u (p.read i.1 j,l) * t (l,q.read i.2 j)) (z*c))
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hv,hw,View.pair,View.dual,Finset.prod_mul_distrib]
  ring

end

theorem Codec.named (c : Codec Γ m) (t : Table) (ht : t ∈ grouped Γ m) :
    Pure k Γ (c.view t.slots) t.val := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  change Pure k Γ (c.view (sheets Γ m s.slots).slots) ((sheets Γ m s.slots).tensor s.val)
  rw [c.back (Live.named (x := s.val) hs)]
  exact ⟨s.val,1,.named hs,fun i => (one_mul _).symm⟩

theorem Codec.pure (c : Codec Γ m) (h : Draw k (grouped Γ m) a x) :
    Pure k Γ (c.view a) x := by
  induction h with
  | named ht => exact c.named _ ht
  | scalar z _ => exact ⟨_,z,.scalar 1 k.one_mem,fun _ => by simp⟩
  | @wire I _ _ _ n s hu =>
    obtain ⟨hr,hb⟩ := c.valid ⟨I,n⟩ hu
    exact Pure.wire _ hr hb.1 s
  | scale z _ _ ih => exact ih.scale z
  | pair _ _ ih ig => exact ih.pair ig
  | perm p _ ih => exact ih.perm (c.along p)
  | trace ht ih =>
    rw [view,view,c.dual] at ih
    exact ih.trace (c.bijective (live_draw ht).right.left)
  | join _ ht ih ig =>
    rw [view,c.dual] at ih
    rw [view] at ig
    exact ih.join ig (c.bijective (live_draw ht).left)

theorem unpack (ha : Live Γ a) {v : (sheets Γ m a).ι → ℂ}
    (h : Draw k (grouped Γ m) (sheets Γ m a).slots v) :
    ∃ (x : A → ℂ) (z : ℂ), Draw k Γ a x ∧ v = z • (sheets Γ m a).tensor x := by
  obtain ⟨c⟩ := Codec.exists_for Γ m
  have he := c.pure h
  rw [c.back ha] at he
  obtain ⟨x,z,hx,hv⟩ := he
  exact ⟨x,z,hx,funext hv⟩

end Holant.Replica

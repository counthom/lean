import Holant.Incidence

/-!
# Product observables on grouped ports

Only the observable is a product over sheets. Its sign is still the sign
of the single port on which the observable acts.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical

variable {A B I : Type} {Γ : Menu} {m : ℕ} {a : Bundle A}

def ProductTest (Γ : Menu) (M : Fin m → ArrayM) (N : ArrayM) : Prop :=
  ∀ s ∈ sites Γ, ∀ i j : Fin m → s.ι, N (groupedSite Γ m s) i j =
    ∏ t, M t s (i t) (j t)

def Port.batch (M : Fin m → ArrayM) (i j : Fin m → A) (p : Port A) :=
  sign p.pos * ∏ t, p.entry (M t p.site) (i t) (j t)

theorem one_pow_read {x y : I} (r : I ≃ (Fin m → B)) :
    (1 : Sq I) x y = ∏ t, (1 : Sq B) (r x t) (r y t) := by
  by_cases he : x = y
  · simp [he,one_apply]
  have h : ¬ ∀ t, r x t = r y t := fun ht => he (r.injective (funext ht))
  obtain ⟨t,ht⟩ := not_forall.mp h
  rw [one_apply,ite_eq_right he]
  symm
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  exact one_apply_ne ht

theorem Port.left_entry (p : Port A) (i j : A × B) (M : ArrayM) :
    (p.left B).entry (M p.site) i j =
      p.entry (M p.site) i.1 j.1 * (1 : Sq B) i.2 j.2 := by
  by_cases h : i.2 = j.2 <;> cases he : p.pos <;> simp [entry,left,one_apply,h,he]

theorem Port.right_entry (p : Port B) (i j : A × B) (M : ArrayM) :
    (p.right A).entry (M p.site) i j =
      (1 : Sq A) i.1 j.1 * p.entry (M p.site) i.2 j.2 := by
  by_cases h : i.1 = j.1 <;> cases he : p.pos <;> simp [entry,right,one_apply,h,he]

theorem Port.batch_left (M : Fin m → ArrayM) (f : Sheets m A) (g : Sheets m B)
    (i j : f.ι × g.ι) (p : Port A) :
    Port.batch M ((f.pair g).read i) ((f.pair g).read j) (p.left B) =
      Port.batch M (f.read i.1) (f.read j.1) p * (1 : Sq g.ι) i.2 j.2 := by
  change sign p.pos * (∏ t, (p.left B).entry (M t p.site)
    (f.read i.1 t,g.read i.2 t) (f.read j.1 t,g.read j.2 t)) = _
  rw [one_pow_read g.read]
  simp only [Port.left_entry,Finset.prod_mul_distrib,batch,mul_assoc]

theorem Port.batch_right (M : Fin m → ArrayM) (f : Sheets m A) (g : Sheets m B)
    (i j : f.ι × g.ι) (p : Port B) :
    Port.batch M ((f.pair g).read i) ((f.pair g).read j) (p.right A) =
      (1 : Sq f.ι) i.1 j.1 * Port.batch M (g.read i.2) (g.read j.2) p := by
  change sign p.pos * (∏ t, (p.right A).entry (M t p.site)
    (f.read i.1 t,g.read i.2 t) (f.read j.1 t,g.read j.2 t)) = _
  rw [one_pow_read f.read]
  simp only [Port.right_entry,Finset.prod_mul_distrib,batch,mul_left_comm]

theorem ProductTest.ports {M : Fin m → ArrayM} {N : ArrayM} (h : ProductTest Γ M N)
    (ha : Live Γ a) (i j : (sheets Γ m a).ι) :
    localSum N (sheets Γ m a).slots i j =
      ((ports a).map (Port.batch M ((sheets Γ m a).read i) ((sheets Γ m a).read j))).sum := by
  induction a with
  | empty => rfl
  | @atom I n s _ _ =>
    let r : Site := ⟨I,n⟩
    have hr : r ∈ sites Γ := (mem_sites _ _).mpr (ha _ _ ⟨rfl,rfl⟩)
    change Fin m → I at i j
    cases s
    · simp [sheets,localSum,Replica.ports,Port.batch,sign,Port.entry]
      exact h r hr j i
    · simp [sheets,localSum,Replica.ports,Port.batch,sign,Port.entry]
      exact h r hr i j
  | pair a b ha' hb' =>
    let f := sheets Γ m a
    let g := sheets Γ m b
    change f.ι × g.ι at i j
    change localSum N (f.slots ⊙ₕ g.slots) i j =
      ((Replica.ports (a ⊙ₕ b)).map (Port.batch M ((f.pair g).read i) ((f.pair g).read j))).sum
    rw [localSum,Matrix.add_apply,kroneckerMap_apply,kroneckerMap_apply,
      Replica.ports,List.map_append,List.sum_append,List.map_map,List.map_map]
    simp only [Function.comp_def,Port.batch_left,Port.batch_right,list_sum_mul,list_mul_sum]
    rw [ha' ha.left,hb' ha.right]

end Holant.Replica

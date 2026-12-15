import Holant.ReplicaSites

/-!
# Marginals evaluated on local observables

A reading is the linear functional of one marginal, transposed on
negative occurrences. The sign of the occurrence is kept separately.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {A : Type} {Γ : Menu} {m : ℕ}

structure Reading where
  site : Site
  pos : Bool
  form : Sq site.ι → ℂ
  zero : form 0 = 0

def Port.reading [Fintype A] (v : A → ℂ) (p : Port A) : Reading where
  site := p.site
  pos := p.pos
  form M := ∑ i, ∑ j, star (v i) * p.entry M i j * v j
  zero := by simp [Port.entry]

def readings (Γ : Menu) : List Reading :=
  Γ.flatMap fun t => (ports t.slots).map (Port.reading t.val)

def Reading.val (M : ArrayM) (r : Reading) := r.form (M r.site)
def Reading.signed (M : ArrayM) (r : Reading) := sign r.pos * r.val M
def Reading.powers (M : Fin m → ArrayM) (r : Reading) := sign r.pos * ∏ t, r.val (M t)

theorem sum_ports {P : Type*} (l : List P) [Fintype A] (v : A → ℂ) (f : A → A → P → ℂ) :
    star v ⬝ᵥ ((Matrix.of fun i j => (l.map (f i j)).sum) *ᵥ v) =
      (l.map fun p => ∑ i, ∑ j, star (v i) * f i j p * v j).sum := by
  induction l with
  | nil => simp [dotProduct,mulVec]
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons] at *
    simp only [dotProduct,mulVec,Pi.star_apply,of_apply,Finset.mul_sum,mul_assoc] at *
    rw [← ih]
    simp only [mul_add,add_mul,Finset.sum_add_distrib]

theorem moment_readings (t : Table) (M : ArrayM) :
    moment M t = (((ports t.slots).map (Port.reading t.val)).map (Reading.signed M)).sum := by
  have he : localSum M t.slots = Matrix.of (fun i j =>
      ((ports t.slots).map (Port.test M i j)).sum) :=
    Matrix.ext fun i j => localSum_ports t.slots M i j
  rw [moment,he,sum_ports,List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply,Reading.signed,Reading.val,Port.reading,Port.test,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem total_readings (Γ : Menu) (M : ArrayM) :
    total Γ M = ((readings Γ).map (Reading.signed M)).sum := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih =>
    simp only [total,readings,List.map_cons,List.flatMap_cons,List.map_append,List.sum_append,
      List.sum_cons] at *
    rw [moment_readings,ih]

theorem table_moment {B : Type} [inst : Fintype B] (a : Bundle B) (v : B → ℂ) (M : ArrayM) :
    moment M (tab a v) = star v ⬝ᵥ (localSum M a *ᵥ v) := by
  cases Subsingleton.elim inst (finiteTable (tab a v))
  rfl

theorem batch_reading [Fintype A] (p : Port A) (v : A → ℂ)
    (M : Fin m → ArrayM) (f : Sheets m A) [Fintype f.ι] :
    (∑ i : f.ι, ∑ j : f.ι, star (f.tensor v i) *
      Port.batch M (f.read i) (f.read j) p * f.tensor v j) =
       (p.reading v).powers M := by
  let z (t : Fin m) (i j : A) := star (v i) * p.entry (M t p.site) i j * v j
  change _ = sign p.pos * ∏ t, ∑ i, ∑ j, z t i j
  rw [Fintype.prod_sum (fun t i => ∑ j, z t i j),Finset.mul_sum]
  refine Fintype.sum_equiv f.read _ _ fun i => ?_
  rw [Fintype.prod_sum (fun t j => z t (f.read i t) j),Finset.mul_sum]
  refine Fintype.sum_equiv f.read _ _ fun j => ?_
  simp only [Sheets.tensor,purePower,Port.batch,z,Finset.prod_mul_distrib,star_prod]
  ring

theorem ProductTest.moment {M : Fin m → ArrayM} {N : ArrayM} (h : ProductTest Γ M N)
    (t : Table) (ht : t ∈ Γ) :
    Replica.moment N ((sheets Γ m t.slots).name t.val) =
      (((Replica.ports t.slots).map (Port.reading t.val)).map (Reading.powers M)).sum := by
  let f := sheets Γ m t.slots
  let := @Fintype.ofFinite _ f.slots.finite
  have he : localSum N f.slots = Matrix.of (fun i j =>
      ((Replica.ports t.slots).map (Port.batch M (f.read i) (f.read j))).sum) :=
    Matrix.ext fun i j => h.ports (Live.named (x := t.val) ht) i j
  change Replica.moment N (tab f.slots (f.tensor t.val)) = _
  rw [table_moment,he,sum_ports,List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun p _ => batch_reading p t.val M f))

theorem ProductTest.total {M : Fin m → ArrayM} {N : ArrayM} (h : ProductTest Γ M N) :
    Replica.total (grouped Γ m) N = ((readings Γ).map (Reading.powers M)).sum := by
  have he (l : Menu) (hl : l ⊆ Γ) :
      (l.map (fun t => Replica.moment N ((sheets Γ m t.slots).name t.val))).sum =
        ((readings l).map (Reading.powers M)).sum := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.map_cons,List.sum_cons,h.moment t (hl List.mem_cons_self),
        ih (fun _ hx => hl (List.mem_cons_of_mem _ hx))]
      simp [readings]
  rw [Replica.total,grouped,List.map_map]
  exact he Γ (List.Subset.refl _)

end Holant.Replica

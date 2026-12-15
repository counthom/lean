import Holant.PathBranching
import Holant.ResidualHalfNames

/-!
# Multiplicities indexed by finite projected paths

All strings of a given length are available as indices. Unused strings
have size one and drop out of the product.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Path.System
open Classical Replica Residual

variable {k : Subfield ℂ} {Γ : Menu} {D : Type} {n : ℕ}

def extend (w : Fin n → D) (e : D) : Fin (n+1) → D :=
  Fin.snoc (α := fun _ => D) w e

def trim (w : Fin (n+1) → D) : Fin n → D := fun j => w j.castSucc

theorem trim_extend (w : Fin n → D) (e : D) : trim (extend w e) = w :=
  Fin.init_snoc (α := fun _ => D) e w

theorem extend_trim (w : Fin (n+1) → D) : extend (trim w) (w (Fin.last n)) = w :=
  Fin.snoc_init_self (α := fun _ => D) w

theorem letters (w : Fin n → D) (e : D) : List.ofFn (extend w e) = List.ofFn w ++ [e] := by
  rw [List.ofFn_succ',List.concat_eq_append]
  change List.ofFn (trim (extend w e)) ++ [extend w e (Fin.last n)] = _
  rw [trim_extend,extend,Fin.snoc_last]

variable (g : System k Γ D) (i : D) (s : g.S i)

def size (w : Fin n → D) := degree (g.alg i s (List.ofFn w))

theorem positive (w : Fin n → D) : 0 < g.size i s w := (g.simple i s _).positive

variable [Fintype D]

theorem children (w : Fin n → D) :
    (∏ e, g.size i s (extend w e)) = g.size i s w := by
  simp_rw [size,letters]
  exact (g.branching i s _).size

theorem le_parent (w : Fin (n+1) → D) : g.size i s w ≤ g.size i s (trim w) := by
  apply Nat.le_of_dvd (g.positive i s _)
  rw [← g.children i s (trim w)]
  have h := Finset.dvd_prod_of_mem (fun e => g.size i s (extend (trim w) e))
    (Finset.mem_univ (w (Fin.last n)))
  rwa [extend_trim] at h

theorem total (n : ℕ) : (∏ w : Fin n → D, g.size i s w) = Fintype.card (g.V i s) := by
  induction n with
  | zero =>
    rw [Fintype.prod_unique,size,List.ofFn_zero,alg_nil,degree_whole]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => D)).prod_comp (g.size i s),
      Fintype.prod_prod_type,Finset.prod_comm]
    exact (Finset.prod_congr rfl fun w _ => g.children i s w).trans ih

abbrev Part (n : ℕ) := {w : Fin n → D // 2 ≤ g.size i s w}

def parent (w : g.Part i s (n+1)) : g.Part i s n :=
  ⟨trim w.val,w.property.trans (g.le_parent i s w.val)⟩

theorem trim_prod (f : (Fin n → D) → ℕ) (u : ∀ w, g.size i s w = 1 → f w = 1) :
    (∏ w : g.Part i s n, f w.val) = ∏ w, f w := by
  refine Fintype.prod_of_injective Subtype.val Subtype.val_injective _ _ (fun w h => ?_)
    (fun _ => rfl)
  have he : ¬2 ≤ g.size i s w := fun hw => h ⟨⟨w,hw⟩,rfl⟩
  have hp := g.positive i s w
  exact u w (by omega)

theorem part_total (n : ℕ) :
    (∏ w : g.Part i s n, g.size i s w.val) = Fintype.card (g.V i s) :=
  (g.trim_prod i s (g.size i s) (fun _ h => h)).trans (g.total i s n)

theorem part_split (x : g.Part i s n) :
    (∏ w : g.Part i s (n+1) with g.parent i s w = x, g.size i s w.val) =
      g.size i s x.val := by
  let f (w : Fin (n+1) → D) := if trim w = x.val then g.size i s w else 1
  have h (w) (hw : g.size i s w = 1) : f w = 1 := by simp [f,hw]
  rw [Finset.prod_filter]
  refine Eq.trans (b := ∏ w : g.Part i s (n+1), f w.val) ?_ ?_
  · exact Finset.prod_congr rfl fun w _ => by simp only [f,Subtype.ext_iff,parent]
  rw [g.trim_prod i s f h,← (Fin.snocEquiv (fun _ : Fin (n+1) => D)).prod_comp f,
    Fintype.prod_prod_type,← g.children]
  refine Finset.prod_congr rfl fun e _ => ?_
  change (∏ y : Fin n → D, if trim (extend y e) = x.val then g.size i s (extend y e) else 1) = _
  simp [trim_extend]

end Holant.Layout.Path.System

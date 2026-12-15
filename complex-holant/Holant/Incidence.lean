import Holant.Moments
import Holant.Sheets

/-!
# The individual occurrences contributing to a marginal equation

A port records a coordinate and equality of all the other coordinates.
Two slots of a loop give two distinct occurrences.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical

variable {A B : Type} {Γ : Menu} {m : ℕ}

structure Port (A : Type) where
  site : Site
  pos : Bool
  read : A → site.ι
  same : A → A → Prop

def Port.left (B : Type) (p : Port A) : Port (A × B) :=
  ⟨p.site,p.pos,fun i => p.read i.1,fun i j => p.same i.1 j.1 ∧ i.2 = j.2⟩
def Port.right (A : Type) (p : Port B) : Port (A × B) :=
  ⟨p.site,p.pos,fun i => p.read i.2,fun i j => i.1 = j.1 ∧ p.same i.2 j.2⟩

def ports : {A : Type} → Bundle A → List (Port A)
  | _, .empty => []
  | _, @Bundle.atom I n b _ _ => [⟨⟨I,n⟩,b,id,fun _ _ => True⟩]
  | _, @Bundle.pair I J a b =>
    (ports a).map (Port.left J) ++ (ports b).map (Port.right I)

def sign (b : Bool) : ℂ := if b then 1 else -1

def Port.entry (p : Port A) (M : Sq p.site.ι) (i j : A) :=
  if p.same i j then if p.pos then M (p.read i) (p.read j) else M (p.read j) (p.read i) else 0

def Port.test (M : ArrayM) (i j : A) (p : Port A) :=
  sign p.pos * p.entry (M p.site) i j

theorem Port.test_left (M : ArrayM) (i j : A × B) (p : Port A) :
    Port.test M i j (p.left B) = Port.test M i.1 j.1 p * (1 : Sq B) i.2 j.2 := by
  by_cases h : i.2 = j.2 <;> cases he : p.pos <;> simp [test,entry,left,one_apply,h,he]

theorem Port.test_right (M : ArrayM) (i j : A × B) (p : Port B) :
    Port.test M i j (p.right A) = (1 : Sq A) i.1 j.1 * Port.test M i.2 j.2 p := by
  by_cases h : i.1 = j.1 <;> cases he : p.pos <;> simp [test,entry,right,one_apply,h,he]

theorem list_sum_mul {I : Type*} (l : List I) (f : I → ℂ) (z : ℂ) :
    (l.map (fun i => f i * z)).sum = (l.map f).sum * z := by
  induction l <;> simp_all [add_mul]

theorem list_mul_sum {I : Type*} (l : List I) (f : I → ℂ) (z : ℂ) :
    (l.map (fun i => z * f i)).sum = z * (l.map f).sum := by
  induction l <;> simp_all [mul_add]

theorem localSum_ports (a : Bundle A) (M : ArrayM) (i j : A) :
    localSum M a i j = ((ports a).map (Port.test M i j)).sum := by
  induction a with
  | empty => simp [ports,localSum]
  | @atom I n s _ _ => cases s <;> simp [localSum,ports,Port.test,sign,Port.entry]
  | pair a b ha hb =>
    rw [localSum,Matrix.add_apply,kroneckerMap_apply,kroneckerMap_apply,ha,hb,
      ports,List.map_append,List.sum_append,List.map_map,List.map_map]
    simp only [Function.comp_def,Port.test_left,Port.test_right,list_sum_mul,list_mul_sum]

theorem port_used (a : Bundle A) (p : Port A) (h : p ∈ ports a) : p.site ∈ used a := by
  induction a with
  | empty => contradiction
  | atom => obtain rfl := List.mem_singleton.mp h; exact Finset.mem_singleton_self _
  | pair a b ha hb =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact Finset.mem_union_left _ (ha q hq)
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact Finset.mem_union_right _ (hb q hq)

end Holant.Replica

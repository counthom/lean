import Holant.Unpack
import Holant.DiagramCone

/-!
# The typed replica lemma

Balance on every positive grouped power implies adjoint stability on all
projective diagram closures. The hypothesis only needs the original list
and its grouped copies. It does not quantify over any extensions.
-/

noncomputable section
namespace Holant.Replica
open Classical

variable {Γ : Menu} {A : Type} {a : Bundle A} {x : A → ℂ} {m : ℕ} {k : Subfield ℂ}

def Sheets.inSpan (p : Sheets m A) (k : Subfield ℂ) (Γ : Menu) (x : A → ℂ) :=
  p.tensor x ∈ Space k Γ p.slots

theorem Sheets.star (p : Sheets m A) (x : A → ℂ) :
    p.dual.tensor (fun i => Star.star (x i)) = fun i => Star.star (p.tensor x i) := by
  funext i
  simp [Sheets.dual,tensor,purePower,star_prod]
  rfl

theorem grouped_degree (ha : Live Γ a)
    (h : (sheets Γ m a).inSpan k (grouped Γ m) x) :
    purePower m x ∈ Degrees (Draw k Γ a) m := by
  let p := sheets Γ m a
  let R : (p.ι → ℂ) →ₗ[ℂ] PowerSpace m A := {
    toFun := fun u i => u (p.read.symm i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have he (y : A → ℂ) : R (p.tensor y) = purePower m y := by
    funext i
    exact congrArg (purePower m y) (p.read.apply_symm_apply i)
  have hc : Space k (grouped Γ m) p.slots ≤ (Degrees (Draw k Γ a) m).comap R := by
    apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨y,z,hy,rfl⟩ := unpack (k := k) (m := m) ha hw
    change R (z • p.tensor y) ∈ Degrees (Draw k Γ a) m
    rw [map_smul,he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y,hy,rfl⟩)
  rw [← he]
  exact hc h

def AllBalanced (Γ : Menu) : Prop := ∀ m > 0, BalancedList (grouped Γ m)

theorem AllBalanced.names (h : AllBalanced Γ) (k : Subfield ℂ) : NamedAdjoints k Γ := by
  intro t ht
  apply Cone.of_degrees
  intro m hm
  have ha : Live Γ t.slots := Live.named (x := t.val) ht
  apply grouped_degree (k := k) ha.dual
  rw [sheets_dual,Sheets.inSpan,Sheets.star]
  exact (h m hm).named k _ (grouped_mem ht)

theorem typed_replica (h : AllBalanced Γ) (k : Subfield ℂ) : StableCones k Γ :=
  (h.names k).stable

end Holant.Replica

import Holant.Preservation
import Holant.LoopInvariants

/-!
# Isolating two loop positions as new independent types
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical

variable {A B : Type} {a : Bundle A} {b : Bundle B} {k : Subfield ℂ} {Γ Δ : Menu}

theorem Tagged.of_nodup (h : (marks Γ).Nodup) : Tagged Γ := by
  intro s
  have hh : (fun t => decide (t = s)) = (fun t => t == s) := by
    funext t
    exact Bool.eq_iff_iff.mpr (by simp)
  rw [hh,← List.countP_eq_length_filter,← List.count_eq_countP]
  exact List.nodup_iff_count_le_one.mp h s

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem loop_tagged (m n : ℕ) (hne : m ≠ n) (M : Sq (A × B)) :
    let a := Bundle.atom A m true ⊙ₕ Bundle.atom B n true
    Tagged [arrow a a M] := by
  dsimp only
  apply Tagged.of_nodup
  have hh : (⟨A,m⟩ : Site) ≠ ⟨B,n⟩ := fun e => hne (congrArg Site.name e)
  simp [marks,arrow,tab,Bundle.dual,ports,Port.left,Port.right,hh,Ne.symm hh]

omit [Fintype A] [Nonempty A] in
theorem Live.identity [d : DecidableEq A] (h : Live Γ a) : Has k Γ a 1 := by
  obtain rfl : d = Classical.typeDecidableEq A := Subsingleton.elim _ _
  exact h.wires

variable [DecidableEq A] [DecidableEq B]

theorem Live.retag (hg : Γ.over k) (h : Live Γ a) :
    ∃ (Δ : Menu) (n : ℕ), Extends k Γ Δ ∧ Γ.fresh n ∧ ¬ Δ.fresh n ∧
      HasMap k Δ a (Bundle.atom A n true) 1 ∧ HasMap k Δ (Bundle.atom A n true) a 1 := by
  obtain ⟨n,hn⟩ := Γ.fresh_exists
  let T := Bundle.atom A n true
  let Λ := imageNames a n (1 : Sq A) 1 ++ Γ
  have he : Menu.over Λ k := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact fun i => Over.one i.1 i.2
    rcases List.mem_cons.mp ht with rfl|ht
    · exact fun i => Over.one i.1 i.2
    exact hg _ ht
  have h₁ : Has k Γ a ((1 : Sq A)*1) := by rw [Matrix.one_mul]; exact h.identity
  refine ⟨Λ,n,⟨(Reach.start hg).next (.image a n hn 1 1 (Matrix.one_mul _) h₁) he,
    List.subset_append_right _ _⟩,hn,?_,.named List.mem_cons_self,.named (.tail _ List.mem_cons_self)⟩
  intro hf
  exact hf (arrow a T 1) List.mem_cons_self (by simp [arrow,tab,Bundle.labels,T,Bundle.dual])

theorem retag_pair (hg : Γ.over k) {M : Sq (A × B)} (h : Has k Γ (a ⊙ₕ b) M) :
    ∃ (u : Bundle A) (v : Bundle B),
      Reach k Γ [arrow (u ⊙ₕ v) (u ⊙ₕ v) M] ∧ Tagged [arrow (u ⊙ₕ v) (u ⊙ₕ v) M] := by
  let t := arrow (a ⊙ₕ b) (a ⊙ₕ b) M
  let Λ : Menu := t :: Γ
  have r : Reach k Γ Λ := (Reach.start hg).name h
  have hl : Live Λ (a ⊙ₕ b) :=
    (Live.named (a := ends (a ⊙ₕ b)) (x := flat M) List.mem_cons_self).left
  obtain ⟨Δ,n,e,_,hn,hx,hx'⟩ := hl.left.retag r.over
  have hb : Live Δ b := by
    intro I i hi
    obtain ⟨w,hw,hu⟩ := hl.right I i hi
    exact ⟨w,e.keep hw,hu⟩
  obtain ⟨Ω,m,f,hm,_,hy,hy'⟩ := hb.retag e.over
  have hne : n ≠ m := fun e => hn (e.symm ▸ hm)
  let u := Bundle.atom A n true
  let v := Bundle.atom B m true
  refine ⟨u,v,?_,loop_tagged n m hne M⟩
  have hM : Has k Λ (a ⊙ₕ b) M := .named List.mem_cons_self
  have hu := Draw.tensorMap (HasMap.keep hx f) hy
  have hv := Draw.tensorMap (HasMap.keep hx' f) hy'
  have hd := HasMap.mul (HasMap.mul hv (HasMap.keep hM (e.trans f))) hu
  change HasMap k Ω (u ⊙ₕ v) (u ⊙ₕ v) (((1 : Sq A) ⊗ₖ (1 : Sq B)) * M * ((1 : Sq A) ⊗ₖ (1 : Sq B))) at hd
  rw [one_kronecker_one,Matrix.one_mul,Matrix.mul_one] at hd
  apply (r.trans (e.trans f).reach).wire
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact hd

end Holant.Replica

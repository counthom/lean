import Holant.LayerGates

/-!
# Wirings on visible families

The two checks for each wiring are on the ambient spaces and on the
physical families with all their labels attached. A contraction may
join unequal spectator bundles.
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A B C I J : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C}
  {k : Subfield ℂ} {H : Submodule ℂ (Sq A)} {L : Submodule ℂ (Sq B)}
  {i : Bundle I} {j : Bundle J}

theorem Available.kron (h : Available k Ω Γ a H) (g : Available k Ω Γ b L) :
    ∃ U, Available k Ω Γ (a ⊙ₕ b) U ∧ ∀ X ∈ H, ∀ Y ∈ L, X ⊗ₖ Y ∈ U := by
  apply h.two g kroneckerBilinear
  · intro I J _ _ i j M N _ _ m n
    exact Draw.perm (.prod (.refl _) (paired_permutation a a.dual b b.dual))
      (Draw.interchange (Draw.pair m n))
  intro X hx Y hy
  exact Space.perm (paired_permutation a a.dual b b.dual)
    (Space.tensor (x := flat X) (y := flat Y) hx hy)

def reindex (e : A ≃ B) : Sq B →ₗ[ℂ] Sq A where
  toFun X := X.submatrix e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Available.perm (h : Available k Ω Γ b L) {e : A ≃ B} (p : Bundle.Perm a b e) :
    Available k Ω Γ a (L.map (reindex e)) := by
  refine h.map _ (fun _ m => m.on_slots p) ?_
  intro X hx
  exact Space.perm (x := flat X) (.prod p.symm (dual_perm p.symm)) hx

variable [Fintype B] {V : Submodule ℂ (Sq (A × B))} {W : Submodule ℂ (Sq (B × C))}

def partialTrace : Sq (A × B) →ₗ[ℂ] Sq A where
  toFun := Interaction.left
  map_add' _ _ := by ext; simp [Interaction.left,Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Interaction.left,Finset.mul_sum]

theorem Available.trace (h : Available k Ω Γ (a ⊙ₕ b) V) :
    Available k Ω Γ a (V.map partialTrace) := by
  have p := paired_permutation a b a.dual b.dual
  apply h.map
  · intro I _ i M _ m
    exact Draw.trace (i := b) (Draw.perm (.symm (.assoc _ _ _))
      (Draw.perm (.prod (.refl _) p) m))
  intro X hx
  exact Space.trace (i := b) (Space.perm (x := flat X) p hx)

def spread (X : Sq (A × B)) : Matrix (A × A) (B × B) ℂ :=
  of fun r s => X (r.1,s.2) (r.2,s.1)

def pack (X : Matrix (A × A) (B × B) ℂ) : Sq (A × B) :=
  of fun r s => X (r.1,s.1) (s.2,r.2)

omit [Fintype B] in
theorem spread_pack (X : Matrix (A × A) (B × B) ℂ) : spread (pack X) = X := rfl
omit [Fintype B] in
theorem pack_spread (X : Sq (A × B)) : pack (spread X) = X := rfl

def splice : Sq (A × B) →ₗ[ℂ] Sq (B × C) →ₗ[ℂ] Sq (A × C) :=
  LinearMap.mk₂ ℂ (fun X Y => pack (spread X * spread Y))
    (fun X Y Z => by
      change pack ((spread X + spread Y) * spread Z) = _
      rw [Matrix.add_mul]; rfl)
    (fun t X Z => by
      change pack ((t • spread X) * spread Z) = _
      rw [Matrix.smul_mul]; rfl)
    (fun X Y Z => by
      change pack (spread X * (spread Y + spread Z)) = _
      rw [Matrix.mul_add]; rfl)
    (fun t X Z => by
      change pack (spread X * (t • spread Z)) = _
      rw [Matrix.mul_smul]; rfl)

theorem spread_splice (X : Sq (A × B)) (Y : Sq (B × C)) :
    spread (splice X Y) = spread X * spread Y := rfl

omit [Fintype B] in
theorem spread_perm (a : Bundle A) (b : Bundle B) :
    Bundle.Perm (ends (a ⊙ₕ b)) (ends a ⊙ₕ (ends b).dual)
      ((Equiv.prodProdProdComm A B A B).trans ((Equiv.refl _).prodCongr
        (Equiv.prodComm _ _))) := by
  unfold ends
  rw [Bundle.dual_pair,Bundle.dual_pair,Bundle.dual_dual]
  exact (paired_permutation a b a.dual b.dual).trans (.prod (.refl _) (.comm _ _))

theorem Available.link (h : Available k Ω Γ (a ⊙ₕ b) V)
    (g : Available k Ω Γ (b ⊙ₕ c) W) :
    ∃ U, Available k Ω Γ (a ⊙ₕ c) U ∧ ∀ X ∈ V, ∀ Y ∈ W, splice X Y ∈ U := by
  apply h.two g splice
  · intro I J _ _ i j M N _ _ m n
    have p := Draw.perm (.prod (.refl _) (spread_perm a b)) m
    have q := Draw.perm (.prod (.refl _) (spread_perm b c)) n
    have u := Draw.perm (.symm (.assoc _ _ _)) p
    have v := Draw.perm (((Bundle.Perm.assoc j (ends b) (ends c).dual).symm.trans
      (.prod (.comm j _) (.refl _))).trans (.assoc _ _ _)) q
    exact Draw.perm (.prod (.refl _) (spread_perm a c).symm)
      (Draw.interchange (Draw.join (i := ends b) u v))
  intro X hx Y hy
  have p := Space.perm (x := flat X) (spread_perm a b) hx
  have q := Space.perm (x := flat Y) (spread_perm b c) hy
  exact Space.perm (spread_perm a c).symm (Space.join (i := ends b) p q)

end Holant.Tower

import Holant.Torsion
import Holant.Units

/-!
# A uniform exponent for projectively rational matrices

Adjoining at most d roots of a degree d polynomial costs at most d^d.
Every quotient of products of eigenvalues lives in this one extension.
-/

open Matrix Polynomial IntermediateField
noncomputable section
namespace Holant.Words
open Classical

variable {F : Type} [Field F] [Algebra F ℂ] {A : Type} [Fintype A] [DecidableEq A]
  {K : Subfield ℂ} {M : Sq A}

theorem roots_degree (p : F[X]) (hp : p.Monic) (s : Finset ℂ)
    (hs : ∀ z ∈ s, aeval z p = 0) :
    ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧
      Module.finrank F L ≤ p.natDegree ^ s.card ∧ ∀ z ∈ s, z ∈ L := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥,inferInstance,by simp,by simp⟩
  | @insert x s hn ih =>
    obtain ⟨E,hE,hf,he⟩ := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
    have hx : aeval x (p.map (algebraMap F E)) = 0 := by
      rw [aeval_map_algebraMap,hs x (Finset.mem_insert_self _ _)]
    have hi : IsIntegral E x := ⟨_,hp.map _,hx⟩
    have := adjoin.finiteDimensional hi
    let L := E⟮x⟯
    refine ⟨L.restrictScalars F,Module.Finite.trans (R := F) (A := E) (M := L),?_,?_⟩
    · change Module.finrank F E⟮x⟯ ≤ _
      rw [Finset.card_insert_of_notMem hn,pow_succ,← Module.finrank_mul_finrank F E,
        adjoin.finrank hi]
      apply Nat.mul_le_mul hf
      exact (natDegree_le_of_dvd (minpoly.dvd E x hx) (hp.map _).ne_zero).trans_eq
        (natDegree_map _)
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact mem_adjoin_simple_self E _
      · exact L.algebraMap_mem ⟨z,he z hz⟩

theorem spectrum_degree (h : Over K M) :
    ∃ L : IntermediateField K ℂ, FiniteDimensional K L ∧
      Module.finrank K L ≤ Fintype.card A ^ Fintype.card A ∧ ∀ z ∈ spectrum ℂ M, z ∈ L := by
  let B : Matrix A A K := Matrix.of fun i j => ⟨M i j,h i j⟩
  let s := M.charpoly.roots.toFinset
  have hh : ∀ z ∈ s, aeval z B.charpoly = 0 := by
    intro z hz
    rw [aeval_def,← eval_map]
    change (B.charpoly.map K.subtype).IsRoot z
    rw [← charpoly_map, show B.map K.subtype = M by rfl]
    exact (mem_roots (charpoly_monic M).ne_zero).mp (Multiset.mem_toFinset.mp hz)
  obtain ⟨L,hL,hf,he⟩ := roots_degree _ (charpoly_monic B) s hh
  refine ⟨L,hL,?_,fun z hz => he z (Multiset.mem_toFinset.mpr
    ((mem_roots (charpoly_monic M).ne_zero).mpr (mem_spectrum_iff_isRoot_charpoly.mp hz)))⟩
  rw [charpoly_natDegree_eq_dim] at hf
  have hs : s.card ≤ Fintype.card A := (Multiset.toFinset_card_le _).trans
    ((card_roots' M.charpoly).trans_eq (charpoly_natDegree_eq_dim M))
  by_cases hn : Fintype.card A = 0
  · exact hf.trans_eq (by rw [Nat.eq_zero_of_le_zero (hs.trans_eq hn),hn])
  exact hf.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) hs)

theorem spec_finite (M : Sq A) : (spectrum ℂ M).Finite := by
  apply (M.charpoly.roots.toFinset.finite_toSet).subset
  intro z hz
  exact Multiset.mem_toFinset.mpr
    ((mem_roots (charpoly_monic M).ne_zero).mpr (mem_spectrum_iff_isRoot_charpoly.mp hz))

def Bases (M : Sq A) (m : ℕ) (H : Submonoid ℂˣ) :=
  ∀ z ∈ spectrum ℂ M, ∃ a : H, base a = z^m

theorem bases (L : IntermediateField F ℂ)
    (hl : ∀ z ∈ spectrum ℂ M, z ∈ L) (hu : IsUnit M) {m : ℕ} (hm : 0 < m)
    (ht : ∀ z ∈ L, IsOfFinOrder z → z^m = 1) :
    ∃ H : Submonoid ℂˣ, Monoid.FG H ∧ IsMulTorsionFree H ∧ Bases M m H := by
  let f (z : spectrum ℂ M) := Units.mk0 z.val (show z.val ≠ 0 from
    fun h => (spectrum.zero_notMem_iff _ |>.mpr hu) (h ▸ z.property)) ^ m
  have : Finite (spectrum ℂ M) := spec_finite M
  let H := Submonoid.closure (Set.range f)
  refine ⟨H,(Monoid.fg_iff_submonoid_fg _).mpr
    ((Submonoid.fg_iff _).mpr ⟨_,rfl,Set.finite_range f⟩),?_,?_⟩
  · have hh (a : H) : ∃ v ∈ L, base a = v ^ m := by
      rcases a with ⟨a,ha⟩
      change ∃ v ∈ L, (a : ℂ) = v ^ m
      induction ha using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨z,rfl⟩ := hx
        exact ⟨_,hl _ z.property,by simp [f]⟩
      | one => exact ⟨1,L.one_mem,by simp⟩
      | mul _ _ _ _ h1 h2 =>
        obtain ⟨v,hv,he⟩ := h1
        obtain ⟨w,hw,hf⟩ := h2
        exact ⟨_,L.mul_mem hv hw,by rw [Units.val_mul,he,hf,mul_pow]⟩
    refine ⟨fun n hn a b he => ?_⟩
    obtain ⟨v,hv,hv'⟩ := hh a
    obtain ⟨w,hw,hw'⟩ := hh b
    have hb : base b ≠ 0 := Units.ne_zero _
    have hb' : (w^m)^n ≠ 0 := pow_ne_zero n (hw' ▸ hb)
    have h : base a ^ n = base b ^ n := by
      simpa [base] using congrArg base he
    rw [hv',hw'] at h
    have hf : IsOfFinOrder (v/w) := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨m*n,Nat.mul_pos hm (Nat.pos_of_ne_zero hn),by
        rw [pow_mul,div_pow,div_pow,h,div_self hb']⟩
    have hg := ht _ (L.div_mem hv hw) hf
    rw [div_pow,← hv',← hw'] at hg
    exact base_inj ((div_eq_one_iff_eq hb).mp hg)
  · intro z hz
    exact ⟨⟨_,Submonoid.subset_closure (Set.mem_range_self (f := f) ⟨z,hz⟩)⟩,by simp [base,f]⟩

theorem uniform_bases (K : Subfield ℂ) (hK : BoundedRoots K) (A : Type)
    [Fintype A] [DecidableEq A] :
    ∃ m : ℕ, 0 < m ∧ ∀ M : Sq A, IsUnit M → Over K M →
      ∃ H : Submonoid ℂˣ, Monoid.FG H ∧ IsMulTorsionFree H ∧ Bases M m H := by
  obtain ⟨m,hm,ht⟩ := hK (Fintype.card A ^ Fintype.card A)
  refine ⟨m,hm,fun M hu ho => ?_⟩
  obtain ⟨L,hL,hf,hs⟩ := spectrum_degree ho
  exact bases L hs hu hm fun z hz he => ht z he ((finite_deg L hz).trans hf)

theorem uniform_power (hK : BoundedRoots K) {D : Set (Sq A)}
    (ho : ∀ M ∈ D, ∃ c : ℂ, c ≠ 0 ∧ Over K (c • M))
    (hu : ∀ M ∈ D, IsUnit M) : ∃ m, 0 < m ∧ Uniform D m := by
  obtain ⟨m,hm,hb⟩ := uniform_bases K hK A
  refine ⟨m,hm,fun M hM => ?_⟩
  obtain ⟨c,hc,he⟩ := ho M hM
  have hi : IsUnit (c • M) := (hu M hM).smul (Units.mk0 c hc)
  obtain ⟨H,hg,hf,hs⟩ := hb _ hi he
  exact ⟨c,hc,cyclic_prime (H := H) hi hs⟩

end Holant.Words

import Holant.ResidualSectorLimit

/-!
# Independence of the choices made in extracting the limit tuple

Changing the coordinates of a full matrix algebra is an inner
automorphism. Changing the implementing matrix contributes a scalar.
The coordinate changes telescope on every path. Consequently both
the path comparison and the zero-trace criterion on laps hold for
every extraction, including a different choice at each sector.
-/

namespace Holant.Residual
open Matrix Classical IsLocalRing Detector Detector.Flat
noncomputable section

namespace Detector
variable {k W U D I : Type} [Field k] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]

def Ray (X Y : BasisChange D k) := ∃ a : k, a ≠ 0 ∧ X.val = a • Y.val

namespace Ray
variable {M N P Q : BasisChange D k}

theorem refl (M : BasisChange D k) : Ray M M := ⟨1,one_ne_zero,(one_smul _ _).symm⟩

theorem symm (h : Ray M N) : Ray N M := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a⁻¹,inv_ne_zero ha,by rw [he,smul_smul,inv_mul_cancel₀ ha,one_smul]⟩

theorem trans (h : Ray M N) (g : Ray N P) : Ray M P := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := g
  exact ⟨a*b,mul_ne_zero ha hb,by rw [he,hf,smul_smul]⟩

theorem mul (h : Ray M N) (g : Ray P Q) : Ray (M * P) (N * Q) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := g
  exact ⟨a*b,mul_ne_zero ha hb,by
    rw [Units.val_mul,Units.val_mul,he,hf,Matrix.smul_mul,Matrix.mul_smul,smul_smul]⟩

theorem cancel (h : Ray (M * P) (N * P)) : Ray M N := by
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using h.mul (refl P⁻¹)

theorem trace (h : Ray (M * P) (P * N)) : M.val.trace = 0 ↔ N.val.trace = 0 := by
  have hh := h.mul (refl P⁻¹)
  rw [mul_assoc M,mul_inv_cancel,mul_one] at hh
  obtain ⟨a,ha,he⟩ := hh
  rw [he,Matrix.trace_smul,smul_eq_mul,Units.val_mul,Units.val_mul,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,P.inv_mul,Matrix.one_mul,mul_eq_zero,or_iff_right ha]

theorem of_conjugate [Nonempty D] (h : ∀ X, conjugate M X = conjugate N X) : Ray M N := by
  let b := Matrix.stdBasis k D D
  apply (action_proportional b b _ _).mp
  ext i j
  rw [action_apply,action_apply]
  exact congrArg (fun Z => b.repr Z i) (h (b j))

end Ray

variable [Nonempty D]
  {A C : Realization D W k} {B H : Realization D U k}

omit [DecidableEq W] in
theorem Realization.similar (h : A.space = C.space) :
    ∃ P : BasisChange D k, ∀ X, A.repr X = C.repr (conjugate P X) := by
  have he (X) : ∃ Y, A.repr X = C.repr Y := by
    have hh : A.ambient X ∈ C.space := h ▸ (show A.ambient X ∈ A.space from ⟨X,rfl⟩)
    obtain ⟨Y,hY⟩ := hh
    exact ⟨Y,Matrix.ext fun i j => congrFun hY.symm (i,j)⟩
  choose T hT using he
  let f : Matrix D D k →ₗ[k] Matrix D D k :=
    { toFun := T
      map_add' := fun X Y => C.injective (by rw [← hT,map_add,map_add,← hT,← hT])
      map_smul' := fun c X => C.injective (by
        change C.repr (T (c • X)) = C.repr (c • T X)
        rw [← hT,map_smul,map_smul,← hT]) }
  have hi : Function.Injective f := by
    intro X Y hh
    change T X = T Y at hh
    exact A.injective (by rw [hT,hT Y,hh])
  have hm (X Y) : f (X * Y) = f X * f Y := by
    change T (X*Y) = T X * T Y
    apply C.injective
    rw [← hT,A.mul,C.mul,← hT,← hT]
  obtain ⟨P,hP⟩ := implementation f hi hm
  exact ⟨P,fun X => (hT X).trans (congrArg C.repr (hP X))⟩

omit [Nonempty D] in
theorem conjugate_mul (M N : BasisChange D k) (X : Matrix D D k) :
    conjugate (M * N) X = conjugate M (conjugate N X) := by
  change M.val * N.val * X * (N.inv * M.inv) = M.val * (N.val * X * N.inv) * M.inv
  simp only [Matrix.mul_assoc]

omit [DecidableEq W] in
theorem Flat.Moves.compare [Fintype I] {G : Matrix U (W × I) k}
    {M N P Q : BasisChange D k} (h : Moves G A B M) (g : Moves G C H N)
    (hr : Function.Surjective G.mulVec)
    (hp : ∀ X, A.repr X = C.repr (conjugate P X))
    (hq : ∀ X, B.repr X = H.repr (conjugate Q X)) : Ray (N * P) (Q * M) := by
  apply Ray.of_conjugate
  intro X
  apply H.injective
  apply Flat.unique hr
  intro i
  rw [conjugate_mul,conjugate_mul,← hq]
  exact (g _ i).trans ((congrArg (slice G i * ·) (hp X).symm).trans (h X i).symm)

end Detector

namespace Chain.System
variable {S E X : Type} {d : System S E X}
  {W : S → Type} [∀ u, Fintype (W u)] [∀ u, DecidableEq (W u)]
  {I : E → Type} [∀ e, Fintype (I e)] {k : Type} [Field k]
  {r : ℕ} {hd : d.Local}

/-- The chosen algebra changes telescope along a walk. -/
theorem choice_paths
    (A B : ∀ u, d.dim u = r → Realization (Fin r) (W u) k)
    (G : ∀ e, Matrix (W (d.dst e)) (W (d.src e) × I e) k) (M N : E → Cover.GL k r)
    (ha : ∀ u h, (A u h).space = (B u h).space)
    (hr : ∀ e, d.dim (d.src e) = r → Function.Surjective (G e).mulVec)
    (hm : ∀ e (h : d.dim (d.src e) = r), Flat.Moves (G e) (A _ h)
      (A _ ((same_dim hd e).trans h)) (M e))
    (hn : ∀ e (h : d.dim (d.src e) = r), Flat.Moves (G e) (B _ h)
      (B _ ((same_dim hd e).trans h)) (N e)) :
    ∃ P : ∀ u, d.dim u = r → Cover.GL k r,
      ∀ {u v es}, Walk d.src d.dst u v es → ∀ (hu : d.dim u = r) (hv : d.dim v = r),
        Ray (Cover.read N es * P u hu) (P v hv * Cover.read M es) := by
  have hp (u) (h : d.dim u = r) : ∃ P : Cover.GL k r, ∀ Z,
      (A u h).repr Z = (B u h).repr (conjugate P Z) := by
    have hpos : 0 < r := h ▸ d.positive u
    let : Nonempty (Fin r) := ⟨⟨0,hpos⟩⟩
    exact Realization.similar (ha u h)
  choose P hP using hp
  refine ⟨P,?_⟩
  intro u v es p hu hv
  induction p with
  | nil =>
    rw [Cover.read,Cover.read,one_mul,mul_one]
    exact Ray.refl _
  | @cons e v es p ih =>
    have hpos : 0 < r := hu ▸ d.positive (d.src e)
    let : Nonempty (Fin r) := ⟨⟨0,hpos⟩⟩
    have hh := (same_dim hd e).trans hu
    have he := (hm e hu).compare (hn e hu) (hr e hu) (hP _ hu) (hP _ hh)
    rw [Cover.read,Cover.read,mul_assoc]
    apply ((Ray.refl (Cover.read N es)).mul he).trans
    rw [← mul_assoc,← mul_assoc]
    exact (ih hh hv).mul (Ray.refl _)

/-- Choice-independent projective tests for two fixed endpoints and
choice-independent trace tests on a lap. -/
theorem choice_tests {M N : E → Cover.GL k r} {P : ∀ u, d.dim u = r → Cover.GL k r}
    (h : ∀ {u v es}, Walk d.src d.dst u v es → ∀ (hu : d.dim u = r) (hv : d.dim v = r),
      Ray (Cover.read N es * P u hu) (P v hv * Cover.read M es)) :
    (∀ {u v es fs}, Walk d.src d.dst u v es → Walk d.src d.dst u v fs →
      d.dim u = r → d.dim v = r → Ray (Cover.read M fs) (Cover.read M es) →
      Ray (Cover.read N fs) (Cover.read N es)) ∧
    (∀ {u es}, Walk d.src d.dst u u es → d.dim u = r →
      ((Cover.read M es).val.trace = 0 ↔ (Cover.read N es).val.trace = 0)) := by
  refine ⟨?_,fun p hu => (h p hu hu).trace.symm⟩
  intro u v es fs p q hu hv hq
  exact ((h q hu hv).trans (((Ray.refl _).mul hq).trans (h p hu hv).symm)).cancel

namespace AlgebraicFrames.Table
variable {O : ValuationSubring ℂ} {F : d.AlgebraicFrames O} (R : F.Table hd)
  [∀ e, DecidableEq (I e)] {s : Set k} {x z : k}

/-- The implementation may extract any limiting atom coordinates and
local matrices obeying the indicated transfer identities. -/
theorem specialize_any (ht : d.Tested) (φ : ResidueField O →+* k)
    (hs : s.Infinite) (hx : x ∈ s) (hr : (r : k) ≠ 0)
    (P Q : ∀ u, d.dim u = r → Tree (W u) k)
    (G : ∀ e, k → Matrix (W (d.dst e)) (W (d.src e) × I e) k)
    (M : ∀ u, k → Flat.BasisChange (W u) k)
    (hj : ∀ u h, (P u h).Wire (Q u h) s x z (M u))
    (hg : ∀ e, d.dim (d.src e) = r → Flat.Site (G e) s x z (M (d.src e)) (M (d.dst e)))
    (A B : ∀ u, d.dim u = r → Realization (Fin r) (W u) k) (N : E → Cover.GL k r)
    (ha : ∀ u h, (A u h).space = (P u h).common (Q u h) x)
    (he : ∀ e (h : d.dim (d.src e) = r), Flat.Moves (G e x)
      (A _ h) (A _ ((same_dim hd e).trans h)) (R.lift φ r e))
    (hb : ∀ u h, (B u h).space = (P u h).common (Q u h) z)
    (hn : ∀ e (h : d.dim (d.src e) = r), Flat.Moves (G e z) (B _ h)
      (B _ ((same_dim hd e).trans h)) (N e)) :
    (∀ {u v es fs}, Walk d.src d.dst u v es → Walk d.src d.dst u v fs →
      es.length = fs.length → d.dim u = r → d.dim v = r →
      Ray (Cover.read N fs) (Cover.read N es)) ∧
    (∀ {u es}, Walk d.src d.dst u u es → d.dim u = r →
      ((Cover.read (R.reduced r) es).val.trace = 0 ↔ (Cover.read N es).val.trace = 0)) := by
  obtain ⟨C,L,hc,hl,hp,hq⟩ := R.specialize_reference ht φ hs hx hr P Q G M hj hg A ha he
  obtain ⟨_,hu⟩ := choice_paths (hd := hd) C B (fun e => G e z) L N
    (fun u h => (hc u h).trans (hb u h).symm)
    (fun e h => ((hg e h).local_orbit hx).output _ (Set.mem_insert _ _)) hl hn
  obtain ⟨h1,h2⟩ := choice_tests hu
  exact ⟨fun p q h h' h'' => h1 p q h' h'' (hp p q h h' h''),
    fun p h => (hq p h).trans (h2 p h)⟩

end AlgebraicFrames.Table
end Chain.System
end
end Holant.Residual

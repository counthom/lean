import Holant.Unfolding

/-!
# Physical splitting by the sixth rule

All names, including the old projections and their label, survive together.
A trace projection is enough to produce the premises of the rule.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Unfold Measurement

variable {A I : Type} [Fintype A] [Fintype I] {a : Bundle A} {k : Subfield ℂ}
  {Γ Δ : Menu}

theorem Menu.fresh_pair (Γ : Menu) :
    ∃ i j : ℕ, Γ.fresh i ∧ Γ.fresh j ∧ i ≠ j := by
  obtain ⟨i,hi⟩ := Γ.fresh_exists
  let t := pin i true ()
  obtain ⟨j,hj⟩ := Menu.fresh_exists (t :: Γ)
  refine ⟨i,j,hi,fun u hu => hj u (List.mem_cons_of_mem _ hu),?_⟩
  rintro rfl
  exact hj t List.mem_cons_self (by simp [t,pin,tab,Bundle.labels])

omit [Fintype A] in
theorem Labels.keep [Nonempty I] {p : I → Sq A} {n} (h : Labels k Γ n a p)
    (r : Extends k Γ Δ) : Labels k Δ n a p :=
  ⟨r.over,fun s => r.keep (h.read s),fun s i => r.keep (h.fix s i),
    fun s => r.keep (h.triple s)⟩

theorem Labels.unfold [Nonempty I] [IsAlgClosed k]
    {n : ℕ} (q : Sectors A I) {d : Parts I} (e : Code d q.proj)
    (l : Labels k Γ n a q.proj) (h : Has k Γ (a ⊙ₕ a) (agreement q.proj))
    (g : Has k Γ (a ⊙ₕ a) e.conditional) :
    ∃ (i j : ℕ) (b : Code d q.proj), Γ.fresh i ∧ Γ.fresh j ∧ i ≠ j ∧
      b.conditional = e.conditional ∧ Extends k Γ (b.names a n i j ++ Γ) := by
  obtain ⟨i,j,hi,hj,hij⟩ := Γ.fresh_pair
  obtain ⟨b,hb,hb',he⟩ := e.descend (q.over (h.over l.over)) (g.over l.over)
  refine ⟨i,j,b,hi,hj,hij,he,⟨(Reach.start l.over).next
    (.unfold a n i j hi hj hij q d b (l.read true) h (he.symm ▸ g)) ?_,
    fun _ ht => List.mem_append.mpr (Or.inr ht)⟩⟩
  intro t ht
  rcases List.mem_append.mp ht with hm|hm
  · exact b.over a n i j hb hb' t hm
  · exact l.over t hm

variable [DecidableEq A] {S : Subalgebra ℂ (Sq A)}

structure Split (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (d : MatrixSystem S) where
  [ne : Nonempty d.X]
  prior : Menu
  n : ℕ
  i : ℕ
  j : ℕ
  code : Code d.parts d.central
  extension : Extends k Γ prior
  labels : Labels k prior n a d.central
  gate : Has k prior (a ⊙ₕ a) (agreement d.central)
  swap : Has k prior (a ⊙ₕ a) (d.exchange (fun _ => 1))
  left_fresh : prior.fresh i
  right_fresh : prior.fresh j
  distinct : i ≠ j
  conditional : code.conditional = d.exchange (fun _ => 1)
  legal : Extends k prior (code.names a n i j ++ prior)

theorem MatrixSystem.split [IsAlgClosed k] (d : MatrixSystem S)
    (hg : Γ.over k) {P : Sq (A × A)}
    (hp : TraceProjection S P) (h : Admits k Γ (ends a) (ends a) P) :
    Nonempty (Split k Γ a d) := by
  obtain ⟨Δ,n,ne,r,g,l⟩ := d.controls hg hp h
  rw [d.projection_eq hp] at h
  obtain ⟨Λ,s,w⟩ := ((d.exchange_admits hg h).keep r).realize r.over
  have hw : Has k Λ (a ⊙ₕ a) d.code.conditional := d.code_exchange.symm ▸ w
  obtain ⟨i,j,b,hi,hj,hij,he,t⟩ := Labels.unfold d.sectors d.code (l.keep s) (g.keep s) hw
  exact ⟨⟨Λ,n,i,j,b,r.trans s,l.keep s,g.keep s,w,hi,hj,hij,he.trans d.code_exchange,t⟩⟩

theorem Measurement.Exposed.split [IsAlgClosed k] [ConjField k]
    {i : Bundle I} {F : I → Sq A} (h : Exposed k Γ i a F)
    (hg : Γ.over k) (hi : Alphabet k Γ i) (hq : NoQ k Γ) (hn : Normalized F)
    (e : Separates (Algebra.adjoin ℂ (Set.range F)) {T | Has k Γ a T}) :
    ∃ d : MatrixSystem (Algebra.adjoin ℂ (Set.range F)), Nonempty (Split k Γ a d) := by
  obtain ⟨_,hf,Δ,P,r,hp,g⟩ := h.semisimple hg hi hq hn e
  obtain ⟨d⟩ := hf.system
  obtain ⟨w⟩ := d.split r.over hp g.admits
  exact ⟨d,⟨{ w with extension := r.trans w.extension }⟩⟩

end Holant

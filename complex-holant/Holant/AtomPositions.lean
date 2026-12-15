import Holant.AtomWires

/-!
# The oriented positions of the active circuits

Exactly one summation index occurs at each position. The argument
works even if different sectors support the same projected route.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}

variable (h : a.Stable n) (t : Valid a.closed y)

abbrev Spots := Σ i, starts h (t.val i)

variable {h t}

abbrev inbound (p : Spots h t) : a.Wire t n := a.wire t p.2.val
abbrev outbound (p : Spots h t) : a.Wire t n := a.wire t (mate h p.2.val)
abbrev incoming (p : Spots h t) : a.Darts n := tip p.2.val
abbrev nextDart (p : Spots h t) : a.Darts n := flip (tip (mate h p.2.val))

theorem incoming_present (p : Spots h t) : Present t.val (incoming p) :=
  a.prescribed t (inbound p) _

theorem incoming_forward (p : Spots h t) : Forward h (incoming p) :=
  (mem_starts h _).mp p.2.property

theorem outgoing_forward (p : Spots h t) : Forward h (nextDart p) :=
  ((step h p.2.val).forward h).mpr (incoming_forward p)

theorem incoming_inj : Function.Injective (fun p : Spots h t => incoming p) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ he
  have e : address R N ⟨i,p.val.1⟩ = address R N ⟨j,q.val.1⟩ :=
    congrArg (fun d : a.Darts n => d.1.1) he
  have eq : i = j := (Sigma.mk.inj (a.closed.injective e)).1
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (tip_injective he))

theorem forward_unique {q : a.Strand n} {b c : Bool}
    (hb : Forward h (dart q b)) (hc : Forward h (dart q c)) : b = c := by
  by_contra e
  have he : c = !b := by cases b <;> cases c <;> simp_all
  rw [he,← flip_dart,forward_flip] at hc
  exact hc hb

theorem inbound_inj : Function.Injective (fun p : Spots h t => inbound p) := by
  intro p q e
  apply incoming_inj
  change incoming p = incoming q
  have hp := incoming_forward p
  have hq := incoming_forward q
  unfold incoming at *
  rw [a.wire_tip t p.2.val] at hp ⊢
  rw [a.wire_tip t q.2.val] at hq ⊢
  change inbound p = inbound q at e
  change (a.wire t p.2.val) = (a.wire t q.2.val) at e
  rw [e] at hp ⊢
  rw [forward_unique hp hq]

theorem inbound_onto : Function.Surjective (fun p : Spots h t => inbound p) := by
  intro w
  have hex : ∃ b, Forward h (dart w.val b) := by
    by_cases e : Forward h (dart w.val true)
    · exact ⟨true,e⟩
    exact ⟨false,(forward_flip h (dart w.val true)).mpr e⟩
  obtain ⟨b,hb⟩ := hex
  obtain ⟨i,p,hp⟩ := a.locate t _ (a.prescribed t w b)
  refine ⟨⟨i,⟨p,(mem_starts h p).mpr (hp.symm ▸ hb)⟩⟩,Subtype.ext ?_⟩
  have he : (N i).sign p.1 = b := congrArg (fun d : a.Darts n => d.1.1.2) hp
  rw [a.wire_tip t p,he] at hp
  exact dart_inj b hp

def positions (h : a.Stable n) (t : Valid a.closed y) : Spots h t ≃ a.Wire t n :=
  Equiv.ofBijective inbound ⟨inbound_inj,inbound_onto⟩

theorem outgoing_eq {p q : Spots h t} (e : inbound q = outbound p) :
    incoming q = nextDart p := by
  have hq := incoming_forward q
  have hp := outgoing_forward p
  unfold incoming at hq ⊢
  unfold nextDart at hp ⊢
  rw [a.wire_tip t q.2.val] at hq ⊢
  rw [a.wire_tip t (mate h p.2.val),flip_dart] at hp ⊢
  change a.wire t q.2.val = a.wire t (mate h p.2.val) at e
  rw [e] at hq ⊢
  rw [forward_unique hq hp]

end Holant.Layout.Network.Analysis

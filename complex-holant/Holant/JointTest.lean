import Holant.JointAssignments

/-! # One residual walk computation suffices for all joint support tests -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)

variable {U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X] {S : U → Edge} 
    {G : X → Ports (M ⊕ U)} {x : State (oldInput q t (physicalTypes S)) G}
    {u : State (newInput g t (physicalTypes S)) (Sheets.portList (J ⊕ J) G)}
    (c : Compression.Closed G)

structure PowerTable (x : State (oldInput q t (physicalTypes S)) G) where
  old : LabelsFor k Γ (before g t S) G
  labels : lineCover g t S G
  state : State (newInput g t (physicalTypes S)) (Sheets.portList (J ⊕ J) G)
  copied : MixedCopies g t x state
  available : Available k Γ state
  ordinary : OrdinaryCuts (alignedData g t (identityOps S) labels state)
  limit : Data (after g t S) labels.node
  minimum : Minimum k ⊤ Γ _ labels.node (alignedData g t (identityOps S) labels state) limit
  evaluation : Evaluation minimum (asClosed labels (Sheets.closed _ c))
  total : (∑ a : Choices g t, ∑ b : Sections S, pieceValue g t old a b x) = closedValue x
  powers : ∀ a b, (∑ l, testValue g t labels a b state l) =
    (pieceValue g t old a b x) ^ Fintype.card (J ⊕ J)

theorem power_table [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (wide : ∀ i, 1 < (q (t i)).size)
    (h : Available k Γ x) (safe : SafeInput g t x)
    (r : ∀ i, ResidualData k Γ (S i).port.wire (S i).sectors) :
    Nonempty (PowerTable g t c x) := by
  have b := identity_usable r
  have e := (usable_bank (P := packed g t) (fun i => (g (t i)).supportCarrier)).combine
    (b.lift (J ⊕ J))
  obtain ⟨n⟩ := before_labels g t b G
  obtain ⟨p⟩ := e.labels (Sheets.portList (J ⊕ J) G)
  obtain ⟨y,d,l⟩ := mixed_copies g t wide h
  have f := aligned_mixed g t p c l safe r
  have a := e.family p (Sheets.closed _ c) d
  obtain ⟨z,m,w⟩ := a.ordinary hg hq f (Sheets.closed _ c)
  exact ⟨n,p,y,l,d,f,z,m,w,pieces_total g t n c x,fun i j => pieces_power g t n p c i j l⟩

namespace PowerTable
variable {g t c} (u : PowerTable g t c x)

def test (a : Choices g t) (b : Sections S) :=
  ∑ l, testValue g t u.labels a b u.state l

theorem passes (a : Choices g t) (b : Sections S) :
    u.test a b ≠ 0 ↔ pieceValue g t u.old a b x ≠ 0 := by
  rw [test,u.powers]
  exact ⟨fun h e => h (by rw [e,zero_pow Fintype.card_pos.ne']),fun h => pow_ne_zero _ h⟩

end PowerTable
end Holant.Layout.Network.Faces

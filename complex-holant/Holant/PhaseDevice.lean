import Holant.PhaseCorners

/-!
# Common data for the two branches of a measured type

Extract the measurements in intrinsic sector coordinates together
with the legal names implementing both families in ambient coordinates.
-/

open Matrix
noncomputable section
namespace Holant.Measurement
open Classical Tower
variable {Γ Δ : Menu} {k : Subfield ℂ} {W J : Type} [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Nonempty J] {w : Bundle W} {v : J → J ⊕ J → ℤ}

structure Device (k : Subfield ℂ) (Γ : Menu) (w : Bundle W) (v : J → J ⊕ J → ℤ) where
  B : Type
  [fb : Fintype B]
  [nb : Nonempty B]
  [db : DecidableEq B]
  D : B → Type
  [fd : ∀ b, Fintype (D b)]
  [dd : ∀ b, DecidableEq (D b)]
  [nd : ∀ b, Nonempty (D b)]
  G : B → Type
  [fg : ∀ b, Fintype (G b)]
  [cg : ∀ b, CommGroup (G b)]
  [n₁ : Nonempty (Σ b, G b)]
  [d₁ : DecidableEq (Σ b, G b)]
  [n₂ : Nonempty (Σ b, J → G b)]
  [d₂ : DecidableEq (Σ b, J → G b)]
  S : Corners W D
  total : ∑ b, S.into b 1 = 1
  P : ∀ b, RaySystem (G b) (D b)
  A : Type
  [fa : Fintype A]
  [da : DecidableEq A]
  u : Bundle A
  e : A ≃ (J → W)
  sites : Sites w u e
  id : ℕ
  labels : Labels k Γ id w (fun b => S.into b 1)
  left : NamedLines k Γ (u ⊙ₕ u) (S.aligned P e v)
  right : NamedLines k Γ (ends w) (S.mixed P)
  leftTest : Reads k Γ (label B id) (u ⊙ₕ u) (S.aligned P e v)
  rightTest : Reads k Γ (label B id) (ends w) (S.mixed P)
  resolve : ∀ b, Resolution ((P b).measurement v)
  reverse : ∀ b, Resolution (P b).mixedGate
  centralized : ∀ x g, Commute (S.aligned P e v x)
    ((S.replicas (doubles e)).into x.1 (tensor (fun _ : J ⊕ J => ((P x.1).U g).val)))

attribute [instance] Device.fb Device.nb Device.db Device.fd Device.dd Device.nd
  Device.n₁ Device.d₁ Device.n₂ Device.d₂ Device.fg Device.cg Device.fa Device.da

theorem Measured.device (h : Measured k Γ w v) : Nonempty (Device k Γ w v) := by
  obtain ⟨B,fb,nb,D,fd,dd,nd,G,fg,cg,S,U,hs,P,db,n₁,d₁,n₂,d₂,A,fa,da,u,e,m,
    _,sites,labels,right,tr,_,_,_,left,tl,hp,ht,comm⟩ := h
  have hr := (S.replicas (doubles e)).on_sector (fun b => (P b).measurement v) hp ht
  exact ⟨⟨B,D,G,S,hs,P,A,u,e,sites,m,labels,left,right,tl,tr,hr,fun b => (P b).mixed_resolution,comm⟩⟩

namespace Device
variable (d : Device k Γ w v)

theorem left_lines : ∃ (q : Port) (E : Matrix (d.A × d.A) q.ι ℂ) (R : Matrix q.ι (d.A × d.A) ℂ),
    E * R = ∑ b, (d.S.replicas (doubles d.e)).into b 1 ∧ R * E = 1 ∧
    HasMap k Γ (d.u ⊙ₕ d.u) q.wire E ∧ HasMap k Γ q.wire (d.u ⊙ₕ d.u) R ∧
    Shown k Γ q.wire (fun x => R * d.S.aligned d.P d.e v x * E) ∧
    Resolution (fun x => R * d.S.aligned d.P d.e v x * E) ∧ ResidualWire k Γ q.wire := by
  have he : ∑ x, d.S.aligned d.P d.e v x = ∑ b, (d.S.replicas (doubles d.e)).into b 1 :=
    (d.S.replicas (doubles d.e)).total (G := fun b => J → d.G b) (P := fun b => (d.P b).measurement v) d.resolve
  rw [← he]
  exact named_wire d.left

theorem right_lines : ∃ (q : Port) (E : Matrix (W × W) q.ι ℂ) (R : Matrix q.ι (W × W) ℂ),
    E * R = ∑ b, d.S.matrixSpace.into b 1 ∧ R * E = 1 ∧
    HasMap k Γ (ends w) q.wire E ∧ HasMap k Γ q.wire (ends w) R ∧
    Shown k Γ q.wire (fun x => R * d.S.mixed d.P x * E) ∧
    Resolution (fun x => R * d.S.mixed d.P x * E) ∧ ResidualWire k Γ q.wire := by
  rw [← d.S.mixed_sum d.P]
  exact named_wire d.right

end Device
end Holant.Measurement

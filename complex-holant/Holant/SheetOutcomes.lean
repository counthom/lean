import Holant.SheetEntry

/-! # The named output for each word in the equal-copy measurement -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression.Sheets
open Classical Replica Residual Network Tower Measurement Measurement.Closing Measurement.Device

variable {M U X T Y : Type} [Fintype M] [Fintype U] [Fintype X]
    {p : Port} {q : U → Port} {G : X → Ports (M ⊕ U)}
    {k : Subfield ℂ} {Γ : Menu} {ps : List Port}
open Fusion
variable {K : Type} [Fintype K] [DecidableEq K]
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    (d : Device k Γ p.wire v)
variable [DecidableEq M] [DecidableEq U] (b : M → d.B) (l : 1 < p.size)

abbrev Words := ∀ i, J → d.G (b i)

def line (j : Words d b) (i : M) : Sq (togetherPort d l).port.ι :=
  d.S.aligned d.P d.e v ⟨b i,j i⟩

abbrev Reading (ps : List Port) (j : Words d b) :=
  Converters k Γ ps (togetherPort d l).port (line d b l j)

omit [Fintype M] [DecidableEq M] in
theorem reading (a : d.Installed ps) (j : Words d b) :
    Nonempty (Reading d b l ps j) := by
  choose r u s c using fun i => a.aligned ⟨b i,j i⟩
  exact ⟨r,u,s,fun i => (c i).some⟩

theorem aligned_close (A : Open (coords M p)) (j : Words d b) :
    firstValue (p := onEdges M p) (fun _ => d) b A j j =
      close (Closing.sheets (V := coords M p) (A := coords M (togetherPort d l).port)
        (fun _ => doubles d.e) A) (line d b l j) := by
  have hr : PartialResolution (d.S.aligned d.P d.e v) :=
    (d.S.replicas (doubles d.e)).resolution (G := fun b => J → d.G b)
      (P := fun b => (d.P b).measurement v) d.resolve
  unfold firstValue term
  apply congrArg (close _)
  exact funext fun i => (hr.idempotent ⟨b i,j i⟩).eq

end Holant.Layout.Compression.Sheets

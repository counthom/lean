import Holant.ChosenPhysical

/-!
# Restricting every retained edge to its chosen sector

The new physical port has just one sector. Independent changes on it
are already available at the old sector, including the dual action.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement
variable {U : Type} [Fintype U] [DecidableEq U] {S : U → Edge} (b : Sections S)

abbrev Frames (b : Sections S) := ∀ i, Bundle ((S i).sectors.V (b i))

variable (w : Frames b)

abbrev restrictedPorts := fun i => Tower.port (w i)
abbrev pinned := Compression.edges (restrictedPorts b w)
abbrev uniqueProfile : Profile (pinned b w) := fun _ => ()

def extendGauge (g : Change) (i : U) (t : (S i).sectors.I) (s : Bool) :
    Sq ((S i).sectors.V t) := by
  by_cases e : t = b i
  · subst t
    exact g.matrix ((small (pinned b w) i ()).side s)
  exact 1

omit [DecidableEq U] in
theorem pinned_change (g : Change) :
    ∃ h, changes (sameProfile b) h = changes (uniqueProfile b w) g := by
  have a (i t) : (extendGauge b w g i t false)ᵀ * extendGauge b w g i t true = 1 := by
    by_cases e : t = b i
    · subst t
      simp only [extendGauge]
      exact g.cancel _
    simp only [extendGauge,dite_eq_right e,transpose_one,Matrix.one_mul]
  obtain ⟨h,l⟩ := prescribe S (extendGauge b w g) a
  refine ⟨h,funext fun p => ?_⟩
  refine (l p.1 (b p.1) p.2).trans ?_
  simp only [extendGauge]
  rfl

theorem Robust.pin {v : Bounds (sameProfile b) → ℂ} (e : Robust (sameProfile b) v) :
    Robust (uniqueProfile b w) v := by
  intro u h p L r
  apply e u _ p L r
  apply zClosure_mono _ h
  rintro _ ⟨g,rfl⟩
  obtain ⟨f,t⟩ := pinned_change b w g
  exact ⟨f,congrArg (fun M => across M *ᵥ v) t⟩

end Holant.Layout.Network.Faces

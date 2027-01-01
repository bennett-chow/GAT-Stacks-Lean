import Continuation.DeterminantThom.Calibration.Primitivity.BoundaryRetraction

/-! Original integral model-simplex primitivity and positive Thom normalization. -/


set_option autoImplicit false
noncomputable section
universe u
open Convexity.StdSimplex
namespace DifferentialGeometry.Simplex
variable {I : Type u} [Fintype I] [Nonempty I]

def openCell (I : Type*) [Fintype I] : Set (coordinateSet ℝ I) :=
  {x | ∀ i, 0 < x.val i}

omit [Nonempty I] in
theorem isOpen_openCell : IsOpen (openCell I) := by
  change IsOpen (Set.ofPred (fun x : coordinateSet ℝ I ↦ ∀ i, 0 < x.val i))
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite (fun i ↦
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val))

end DifferentialGeometry.Simplex

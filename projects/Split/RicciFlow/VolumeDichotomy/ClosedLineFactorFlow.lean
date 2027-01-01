/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineFactorGaussian

/-! # A native metric-flow factor from actual product slices

Only independence of the projected transition from the real pole coordinate
is required. The full joint Gaussian transition identity is a separate input
for a Gaussian splitting and is not a consequence of this construction.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory Bamler
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} (P : MetricFlow.{u} I) (X : I → Type u) [∀ t, MetricSpace (X t)]
  (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ P.Slice t)
private local instance (t : I) : MeasurableSpace (X t) := borel (X t)
private local instance (t : I) : BorelSpace (X t) := ⟨rfl⟩

/-- The genuine native factor: its transition starts at the literal zero
section and is pushed forward by the actual product projection. -/
def closedLineFactorFlow (hind : ClosedLineFactorProjectedIndependence P X e) :
    MetricFlow.{u} I where
  Slice := X
  metric _ := inferInstance
  complete := closedLineFactor_complete P X e
  separable := closedLineFactor_separable P X e
  measurableSpace _ := borel _
  borelSpace _ := ⟨rfl⟩
  kernel := closedLineFactorKernel P X e
  markov := closedLineFactorKernel_markov P X e
  kernel_refl := closedLineFactorKernel_refl P X e
  kernel_comp := closedLineFactorKernel_comp P X e hind
  gaussian_regularization := closedLineFactor_gaussian_regularization P X e

/-- Every original row projects to the factor row at the projected pole. -/
theorem closedLineFactorFlow_projected_row
    (hind : ClosedLineFactorProjectedIndependence P X e)
    (s t : I) (hst : s ≤ t) (y : P.Slice t) :
    (P.kernel s t hst y).map (closedLineFactorProjection P X e s) =
      (closedLineFactorFlow P X e hind).kernel s t hst
        (closedLineFactorProjection P X e t y) :=
  closedLineFactor_projected_row P X e hind s t hst y

/-- The original product isometry uses exactly the constructed factor metric. -/
def closedLineFactorFlow_sliceIsometry
    (hind : ClosedLineFactorProjectedIndependence P X e) (t : I) :
    WithLp 2 ((closedLineFactorFlow P X e hind).Slice t × ℝ) ≃ᵢ P.Slice t := e t

end RicciFlow.VolumeDichotomy

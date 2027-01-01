/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# dimension dependence of the exact Hausdorff ball mass

An orthonormal-basis isometry identifies the Hausdorff mass with that in
standard Euclidean space of the same dimension. This does not replace
Mathlib's diameter normalization by a conventional volume normalization.
-/

open Metric
noncomputable section
namespace MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Hausdorff mass of a ball in a finite-dimensional real inner product space
depends only on its dimension and radius, with the exact original normalization. -/
theorem Measure.hausdorffMeasure_ball_eq_euclidean (x : F) (r : ℝ) :
    (Measure.hausdorffMeasure (Module.finrank ℝ F : ℝ) : Measure F) (ball x r) =
      (Measure.hausdorffMeasure (Module.finrank ℝ F : ℝ) :
        Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))) (ball 0 r) := by
  rw [Measure.addHaar_ball_center
    (Measure.hausdorffMeasure (Module.finrank ℝ F : ℝ) : Measure F) x r]
  let e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    (stdOrthonormalBasis ℝ F).repr
  have hh := e.toIsometryEquiv.hausdorffMeasure_image
    (Module.finrank ℝ F : ℝ) (ball (0 : F) r)
  rw [e.toIsometryEquiv.image_ball] at hh
  simpa only [LinearIsometryEquiv.coe_toIsometryEquiv, map_zero] using hh.symm

end MeasureTheory

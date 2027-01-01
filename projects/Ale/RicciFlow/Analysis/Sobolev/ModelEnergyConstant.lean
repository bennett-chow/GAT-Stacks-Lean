/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NestedBallMeasureTransfer

/-! # A model-only constant for normalized scalar Sobolev transfer -/

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace DifferentialGeometry.Analysis.Sobolev
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A positive nonsharp constant depending only on the original Euclidean
model, the diameter bound and the exponent. In the standard `Fin n` model
it depends only on `n`, the diameter bound and the exponent. -/
def modelSobolevEnergyConstant (L : ℝ) (p : ℝ≥0) : ℝ :=
  let c := (2 : ℝ) ^ Module.finrank ℝ E
  let A := (volume : Measure E).real (Metric.ball (0 : E) L) / c
  let B := c * (volume : Measure E).real (Metric.ball (0 : E) (5 * L))
  1 + (eLpNormLESNormFDerivOneConst (volume : Measure E) p : ℝ) * B /
    A ^ ((p : ℝ)⁻¹) * (5 + 2 * (Real.radialSmoothCutoffDerivativeConstant / (4 * L)) ^ 2)

/-- The model constant is positive, including degenerate radii or exponents;
the actual transfer theorem imposes the useful radius and exponent conditions. -/
theorem modelSobolevEnergyConstant_pos (L : ℝ) (p : ℝ≥0) :
    0 < modelSobolevEnergyConstant E L p := by
  unfold modelSobolevEnergyConstant
  positivity

end DifferentialGeometry.Analysis.Sobolev

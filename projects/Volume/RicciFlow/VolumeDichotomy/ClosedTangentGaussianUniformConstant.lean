/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Kernel.BootstrapConstants
import RicciFlow.Bamler.Variance.Centers

/-! # One dimension-and-scalar coefficient for the coarse pair Gaussian -/
noncomputable section
open RicciFlow.Bamler.HeatKernelBootstrap RicciFlow.Bamler.Variance
namespace RicciFlow.VolumeDichotomy

/-- The fixed-point threshold for the denominator64 pair bootstrap. This number
depends only on dimension and scaled scalar deficit, never on a closed source,
pole, time interval, volume or curvature radius. -/
def coarsePairGaussianCoefficient (n : ℕ) (κ : ℝ) : ℝ :=
  let D := kernelBound n κ
  let J := Real.sqrt (260 * ((n : ℝ) / 2 + κ))
  let L := D ^ 2 * (260 : ℝ) ^ (n : ℝ) *
    Real.exp (4 * 260 * ((n : ℝ) / 2 + κ))
  let T := 1 + (4 * L * D ^ 2 + 96 * L ^ 2) * Real.exp (Hn n)
  let C := 4 * Real.log (8 * L) + 2 * Real.log 2 + (n : ℝ) * Real.log 260 +
    (n : ℝ) + (n : ℝ) * Real.log (4 * Real.pi) +
    2 * J * Real.sqrt (Hn n) + 5120 * J ^ 2
  1 + 2 * T + 32 * Real.exp C

/-- The fixed coefficient is strictly positive, including dimension zero.
Only its application to an actual flow needs the geometric dimension bound. -/
theorem coarsePairGaussianCoefficient_pos (n : ℕ) (κ : ℝ) :
    0 < coarsePairGaussianCoefficient n κ := by
  dsimp only [coarsePairGaussianCoefficient]
  positivity

end RicciFlow.VolumeDichotomy

import Continuation.SignatureOrientedSimplex.All

/-! Point normalizations imply the actual smooth fundamental-class condition for the same class. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open IndexTheory.SpinCIndex IndexTheory.SpinCIndex.IntegralRealSmoothHomology
open IndexTheory.SpinCIndex.IntegralLocalOrientationCalibration4
open IndexTheory.SpinCIndex.IntegralPointSimplexCalibration4
open scoped Manifold ContDiff
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "I" => 𝓘(ℝ, E)
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M] [T2Space M]

example (o : ManifoldOrientation I M 4) (u : integralSingularHomology 4 M)
    (h : IntegralOrientedPointSimplexCalibration4 o u) :
    IsSmoothFundamentalClass o (integralRealSmoothHomology I 4 u) :=
  isSmoothFundamentalClass_of_integralOrientedBallCalibration4 o u
    (integralOrientedBallCalibration4_of_pointSimplex o u h)

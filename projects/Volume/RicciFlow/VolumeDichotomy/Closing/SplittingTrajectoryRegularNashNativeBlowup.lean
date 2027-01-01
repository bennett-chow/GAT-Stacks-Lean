/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelBounds
import DifferentialGeometry.Analysis.Parabolic.Euclidean.Nondivergence.LowerOrder
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryEuclideanHeatConstant

/-! # Actual regular-chart blowups in the native PDE coordinates

The fixed chart coordinates and actual chosen pole are retained. The native
nondivergence rescaling operators apply to this literal reflected field;
linear normalization is performed once, on the constant-coefficient limit.
-/
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {J : Set ℝ} {F : MetricFlow.{u} J}

/-- The origin of the same native PDE coordinates is the retained chart point. -/
def regularNativeCoordinateCenter (φ : F.RegularChart) (p : φ.Carrier) : φ.Coord :=
  toEuclidean ((extChartAt (𝓡 φ.dim) p) p)

/-- Parabolic rescaling in reflected time, with the correct density factor. -/
def regularNativeKernelBlowup (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times)
    (r : ℝ≥0) : ℝ → φ.Coord → ℝ :=
  fun σ x => (r : ℝ) ^ φ.dim *
    parabolicRescaleAt r (parabolicPoint (-(t : ℝ)) (regularNativeCoordinateCenter φ p))
      (φ.reflectedKernelChart p (φ.toSpaceTime (p, t))) σ x

/-- The earlier physical clock is exactly `t-r²σ`. This is the actual
transition density at the original pole, evaluated in the same native chart. -/
theorem regularNativeKernelBlowup_eq_actual_density
    (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) (r : ℝ≥0) (σ : ℝ) (x : φ.Coord)
    (hs : (t : ℝ) - (r : ℝ) ^ 2 * σ ∈ φ.openTimes)
    (hst : (t : ℝ) - (r : ℝ) ^ 2 * σ < (t : ℝ)) :
    regularNativeKernelBlowup φ p t r σ x =
      (r : ℝ) ^ φ.dim * φ.kernelDensity (φ.toSpaceTime (p, t))
        ((t : ℝ) - (r : ℝ) ^ 2 * σ)
        ((extChartAt (𝓡 φ.dim) p).symm
          ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
            (regularNativeCoordinateCenter φ p + (r : ℝ) • x))) := by
  unfold regularNativeKernelBlowup parabolicRescaleAt
  rw [φ.reflectedKernelChart_apply]
  have hclock : -(-(t : ℝ) + (r : ℝ) ^ 2 * σ) =
      (t : ℝ) - (r : ℝ) ^ 2 * σ := by ring
  simp only [parabolicPoint_time, parabolicPoint_space]
  rw [hclock, chartValue_regularPartHeatKernel hJ hJl φ _ hs hst]

/-- The original center remains the same pole at every scale. -/
theorem regularNativeKernelBlowup_center
    (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) (r : ℝ≥0) (σ : ℝ)
    (hs : (t : ℝ) - (r : ℝ) ^ 2 * σ ∈ φ.openTimes)
    (hst : (t : ℝ) - (r : ℝ) ^ 2 * σ < (t : ℝ)) :
    regularNativeKernelBlowup φ p t r σ 0 =
      (r : ℝ) ^ φ.dim * φ.kernelDensity (φ.toSpaceTime (p, t))
        ((t : ℝ) - (r : ℝ) ^ 2 * σ) p := by
  rw [regularNativeKernelBlowup_eq_actual_density hJ hJl φ p t r σ 0 hs hst]
  simp only [smul_zero, add_zero, regularNativeCoordinateCenter,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [(extChartAt (𝓡 φ.dim) p).left_inv (mem_extChartAt_source p)]

/-- The actual limiting principal matrix is the inverse of the same physical
metric Gram matrix whose square-root determinant gives the volume density. -/
theorem regularNativePrincipalCoefficient_center
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times)
    (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) :
    parabolicChartPrincipalCoefficient (fun s => φ.metric (-s)) p i j
        (parabolicPoint (-(t : ℝ)) (regularNativeCoordinateCenter φ p)) =
      (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p)⁻¹ i j := by
  simp only [parabolicChartPrincipalCoefficient, euclideanChartPoint,
    parabolicPoint_time, parabolicPoint_space, neg_neg, regularNativeCoordinateCenter,
    ContinuousLinearEquiv.symm_apply_apply, Geometry.Operator.chartInvGramMatrix]
  rw [(extChartAt (𝓡 φ.dim) p).left_inv (mem_extChartAt_source p)]

/-- The density in the actual native slice-mass formula has the very same
metric Gram matrix at the retained center. -/
theorem regularNativeVolumeDensity_center
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) :
    Integral.Measure.chartDensityOnE (φ.metric t) p
        ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
          (regularNativeCoordinateCenter φ p)) =
      Real.sqrt (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).det := by
  simp only [Integral.Measure.chartDensityOnE, Integral.Measure.chartDensity,
    regularNativeCoordinateCenter, ContinuousLinearEquiv.symm_apply_apply]
  rw [(extChartAt (𝓡 φ.dim) p).left_inv (mem_extChartAt_source p)]

/-- The Gram matrix used by both physical identities is genuinely positive
definite, so its inverse and native square root are available. -/
theorem regularNativeGramMatrix_posDef
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) :
    (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).PosDef := by
  exact Tensor.Coordinates.chartGramMatrix_posDef (φ.metric t) p
    (FiberBundle.mem_baseSet_trivializationAt' p)

/-- The actual physical volume factor and the normalization Jacobian cancel
for the one fixed covariance of this very pole and chart. -/
theorem regularNativeVolumeDensity_mul_normalization_jacobian
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) :
    let G := Tensor.Coordinates.chartGramMatrix (φ.metric t) p p
    let hG := regularNativeGramMatrix_posDef φ p t
    Integral.Measure.chartDensityOnE (φ.metric t) p
        ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
          (regularNativeCoordinateCenter φ p)) *
      |LinearMap.det
        ((DifferentialGeometry.Analysis.Parabolic.Euclidean.spdSqrtEquiv G⁻¹ hG.inv :
          φ.Coord →L[ℝ] φ.Coord) : φ.Coord →ₗ[ℝ] φ.Coord)| = 1 := by
  intro G hG
  rw [regularNativeVolumeDensity_center φ p t]
  exact constant_metric_density_mul_normalization_jacobian G hG

end RicciFlow.VolumeDichotomy.Closing

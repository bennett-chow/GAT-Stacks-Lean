/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentGaussianRetention
import RicciFlow.Bamler.MetricFlow.EuclideanFlow

/-! Exact Gaussian-law bridges for the native Euclidean metric-flow line.
The flow is the existing `Bamler.euclideanFlow 1 I`; no product-flow constructor
or Gaussian law for arbitrary metric flows is postulated. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy

/-- The actual linear isometry from the native Euclidean one-space to ℝ. -/
def tangentEuclideanLineIsometry : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm

@[simp] theorem tangentEuclideanLineIsometry_apply (x : EuclideanSpace ℝ (Fin 1)) :
    tangentEuclideanLineIsometry x = x 0 := by
  apply (OrthonormalBasis.singleton (Fin 1) ℝ).repr.injective
  change (OrthonormalBasis.singleton (Fin 1) ℝ).repr
    ((OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm x) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext i
  simpa only [OrthonormalBasis.singleton_repr] using
    congrArg (fun j : Fin 1 => x j) (Subsingleton.elim i 0)

/-- Every coordinate of the native Euclidean heat measure has exactly its
prescribed one-dimensional real Gaussian law. -/
theorem gaussianHeatMeasure_map_coordinate {ι : Type*} [Fintype ι]
    (τ : ℝ≥0) (x : EuclideanSpace ℝ ι) (i : ι) :
    (gaussianHeatMeasure τ x).map (fun y => y i) = gaussianReal (x i) (2 * τ) := by
  classical
  rw [gaussianHeatMeasure_eq_map_pi]
  have hm : Measurable (fun y : EuclideanSpace ℝ ι => y i) := by fun_prop
  rw [Measure.map_map hm (WithLp.measurable_toLp 2 _)]
  change (Measure.pi (fun j => gaussianReal (x j) (2 * τ))).map (Function.eval i) = _
  exact (measurePreserving_eval (fun j => gaussianReal (x j) (2 * τ)) i).map_eq

/-- Exact law of the native Euclidean heat line in its real isometric coordinate. -/
theorem gaussianHeatMeasure_map_tangentEuclideanLineIsometry
    (τ : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) :
    (gaussianHeatMeasure τ x).map tangentEuclideanLineIsometry =
      gaussianReal (tangentEuclideanLineIsometry x) (2 * τ) := by
  have he : (tangentEuclideanLineIsometry : EuclideanSpace ℝ (Fin 1) → ℝ) =
      fun y => y 0 := funext tangentEuclideanLineIsometry_apply
  rw [he]
  exact gaussianHeatMeasure_map_coordinate τ x 0

/-- Euclidean heat measures commute with genuine linear isometric equivalences. -/
theorem gaussianHeatMeasure_map_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (τ : ℝ≥0) (x : E) :
    (gaussianHeatMeasure τ x).map e = gaussianHeatMeasure τ (e x) := by
  simp only [gaussianHeatMeasure]
  rw [← stdGaussian_map e]
  rw [Measure.map_map e.continuous.measurable (by fun_prop),
    Measure.map_map (by fun_prop) e.continuous.measurable]
  congr 1
  funext z
  simp only [Function.comp_apply, map_add, map_smul]

/-- The existing native heat measure on the real line is the actual real
Gaussian with variance twice the elapsed time, also at time zero. -/
theorem gaussianHeatMeasure_real_eq_gaussianReal (τ : ℝ≥0) (x : ℝ) :
    gaussianHeatMeasure τ x = gaussianReal x (2 * τ) := by
  have h := gaussianHeatMeasure_map_linearIsometryEquiv tangentEuclideanLineIsometry τ
    (tangentEuclideanLineIsometry.symm x)
  rw [gaussianHeatMeasure_map_tangentEuclideanLineIsometry,
    LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- A conjugate-kernel row of the primary native Euclidean flow, transported
through the actual line isometry, has exactly the prescribed Gaussian law. -/
theorem euclideanFlow_line_kernel_map_eq_gaussianReal
    (I : Set ℝ) (s t : I) (hst : s ≤ t) (x : (Bamler.euclideanFlow 1 I).Slice t) :
    ((Bamler.euclideanFlow 1 I).kernel s t hst x).map tangentEuclideanLineIsometry =
      gaussianReal (tangentEuclideanLineIsometry x) (2 * Real.toNNReal ((t : ℝ) - s)) :=
  gaussianHeatMeasure_map_tangentEuclideanLineIsometry _ x

/-- The centered line row at a common negative slice is exactly the fixed
Gaussian probability used by the diagonal tensor coupling. -/
theorem euclideanFlow_line_kernel_zero_probability
    (I : Set ℝ) (s t : I) (hst : s ≤ t) :
    ProbabilityMeasure.map ((Bamler.euclideanFlow 1 I).kernelProbability s t hst
      (0 : EuclideanSpace ℝ (Fin 1)))
      tangentEuclideanLineIsometry = tangentLineGaussian (Real.toNNReal ((t : ℝ) - s)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((Bamler.euclideanFlow 1 I).kernel s t hst
    (0 : EuclideanSpace ℝ (Fin 1))).map tangentEuclideanLineIsometry =
      gaussianReal 0 (2 * Real.toNNReal ((t : ℝ) - s))
  simpa only [map_zero] using euclideanFlow_line_kernel_map_eq_gaussianReal I s t hst
    (0 : EuclideanSpace ℝ (Fin 1))

end RicciFlow.VolumeDichotomy

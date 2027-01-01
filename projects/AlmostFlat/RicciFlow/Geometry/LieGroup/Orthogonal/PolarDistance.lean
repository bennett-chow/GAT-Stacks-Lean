/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.Orthogonal.Polar
import RicciFlow.Analysis.Matrix.WeightedPolarCenter
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal

/-! # Intrinsic Frobenius localization of the polar center

The extended Riemannian distance here is the genuine path distance of the
Frobenius pullback metric on the existing orthogonal Lie-group manifold.
The explicit polar path supplies both finiteness and the logarithmic bound,
without choosing a connected component or assuming positive dimension.
-/

noncomputable section
open Filter Function Manifold Set MeasureTheory DifferentialGeometry
open scoped Matrix.Norms.L2Operator Manifold ContDiff Topology

namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The intrinsic speed of the polar path is exactly its matrix Frobenius speed. -/
theorem sqrt_frobeniusMetric_polarIsometrySegment_velocity {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (LinearIsometryEquiv.frobeniusMetric.inner (polarIsometrySegment R A t)
      (mfderiv 𝓘(ℝ, ℝ)
        𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
        (polarIsometrySegment R A) t 1)
      (mfderiv 𝓘(ℝ, ℝ)
        𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
        (polarIsometrySegment R A) t 1)) =
      frobeniusNorm (deriv (polarSegment R A) t) := by
  rw [LinearIsometryEquiv.sqrt_frobeniusMetric_velocity_eq_norm_deriv
    ((contMDiffAt_polarIsometrySegment hR hδ hnear ht).mdifferentiableAt (by simp))]
  rw [(frobeniusCoordinates_polarIsometrySegment_eventuallyEq hR hδ hnear ht).deriv_eq]
  have hd := (frobeniusEuclideanEquiv (n := n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((contDiffAt_polarSegment hR hδ hnear ht).differentiableAt (by simp)).hasDerivAt
  change HasDerivAt (frobeniusEuclideanEquiv ∘ polarSegment R A)
    (frobeniusEuclideanEquiv (deriv (polarSegment R A) t)) t at hd
  rw [hd.deriv, norm_frobeniusEuclideanEquiv]

/-- The actual Riemannian length equals the integral of the estimated Frobenius speed. -/
theorem metricPathELength_polarIsometrySegment_eq {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) :
    metricPathELength LinearIsometryEquiv.frobeniusMetric (polarIsometrySegment R A) 0 1 =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, frobeniusNorm (deriv (polarSegment R A) t)) := by
  have hf : ContinuousOn (fun t => frobeniusNorm (deriv (polarSegment R A) t))
      (Icc (0 : ℝ) 1) := by
    intro t ht
    have hc : ContinuousAt (deriv (polarSegment R A)) t :=
      ((contDiffAt_polarSegment hR hδ hnear ht).continuousAt_fderiv (by simp)).clm_apply
        continuousAt_const
    simpa only [Function.comp_apply, norm_frobeniusEuclideanEquiv] using
      (((frobeniusEuclideanEquiv (n := n)).continuous.continuousAt.comp hc).norm).continuousWithinAt
  rw [metricPathELength_eq]
  trans ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (frobeniusNorm (deriv (polarSegment R A) t))
  · apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact congrArg ENNReal.ofReal
      (sqrt_frobeniusMetric_polarIsometrySegment_velocity hR hδ hnear ⟨ht.1.le, ht.2.le⟩)
  · rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    symm
    apply ofReal_integral_eq_lintegral_ofReal
    · exact (hf.intervalIntegrable_of_Icc zero_le_one).1.mono_set Ioo_subset_Ioc_self
    · exact Filter.Eventually.of_forall fun t => frobeniusNorm_nonneg _

/-- The explicit polar path has logarithmically controlled intrinsic length. -/
theorem metricPathELength_polarIsometrySegment_le {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) :
    metricPathELength LinearIsometryEquiv.frobeniusMetric (polarIsometrySegment R A) 0 1 ≤
      ENNReal.ofReal (-Real.log (1 - δ)) := by
  rw [metricPathELength_polarIsometrySegment_eq hR hδ hnear]
  exact ENNReal.ofReal_le_ofReal (integral_frobeniusNorm_deriv_polarSegment_le hR hδ hnear)

/-- Intrinsic Frobenius distance from an orthogonal anchor to a nearby polar factor. -/
theorem riemannianEDistOf_polarIsometry_le {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) :
    riemannianEDistOf LinearIsometryEquiv.frobeniusMetric
      (orthogonalLinearIsometryEquiv ⟨R, hR⟩) (polarIsometry A) ≤
      ENNReal.ofReal (-Real.log (1 - δ)) := by
  have hp : ContMDiffOn 𝓘(ℝ, ℝ)
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
      1 (polarIsometrySegment R A) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((contMDiffAt_polarIsometrySegment hR hδ hnear ht).of_le (by simp)).contMDiffWithinAt
  have he := edistOf_le_metricPathELength LinearIsometryEquiv.frobeniusMetric zero_le_one hp
  rw [polarIsometrySegment_zero hR, polarIsometrySegment_one] at he
  exact he.trans (metricPathELength_polarIsometrySegment_le hR hδ hnear)

/-- The simpler rational form of the intrinsic localization bound. -/
theorem riemannianEDistOf_polarIsometry_le_div {R A : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : frobeniusNorm (A - R) ≤ δ) :
    riemannianEDistOf LinearIsometryEquiv.frobeniusMetric
      (orthogonalLinearIsometryEquiv ⟨R, hR⟩) (polarIsometry A) ≤
      ENNReal.ofReal (δ / (1 - δ)) := by
  have hp : ContMDiffOn 𝓘(ℝ, ℝ)
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n))
      1 (polarIsometrySegment R A) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((contMDiffAt_polarIsometrySegment hR hδ hnear ht).of_le (by simp)).contMDiffWithinAt
  have he := edistOf_le_metricPathELength LinearIsometryEquiv.frobeniusMetric zero_le_one hp
  rw [polarIsometrySegment_zero hR, polarIsometrySegment_one,
    metricPathELength_polarIsometrySegment_eq hR hδ hnear] at he
  exact he.trans (ENNReal.ofReal_le_ofReal
    (integral_frobeniusNorm_deriv_polarSegment_le_div hR hδ hnear))

/-- A weighted orthogonal center stays intrinsically close to every common cluster anchor.
The samples themselves may be arbitrary matrices; the common orthogonal anchor and
nonnegative normalized weights already suffice for this localization. -/
theorem riemannianEDistOf_weightedPolarIsometry_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (B : ι → Matrix n n ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i - R) ≤ δ) :
    riemannianEDistOf LinearIsometryEquiv.frobeniusMetric
      (orthogonalLinearIsometryEquiv ⟨R, hR⟩) (polarIsometry (weightedMean w B)) ≤
      ENNReal.ofReal (-Real.log (1 - δ)) :=
  riemannianEDistOf_polarIsometry_le hR hδ
    (frobeniusNorm_weightedMean_sub_le w B hw hs R hnear)

end Matrix

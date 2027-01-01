/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeProbability
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashEuclideanProbability

/-! # Actual native kernel probabilities in the one fixed physical normalization -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Determined by the actual pole metric, once and for all positive ages. -/
def regularNativeGaussianNormalization
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) : φ.Coord ≃L[ℝ] φ.Coord :=
  spdSqrtEquiv (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p)⁻¹
    (regularNativeGramMatrix_posDef φ p t).inv

/-- The actual common blowup limit in its fixed physical normalization has
ordinary Euclidean probability rows and the true terminal Dirac trace.
Neither a Jacobian relation nor a probability/Dirac premise is supplied. -/
theorem RegularNativeKernelBlowupLimit.exists_normalized_probability_rows
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r)
    {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times)
    (hct : c < (t : ℝ)) (htd : (t : ℝ) < d)
    (hr : ∀ n, 0 < r n) (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0)) :
    ∃ ν : ℝ → ProbabilityMeasure φ.Coord,
      (∀ σ : ℝ, 0 < σ → (ν σ : Measure φ.Coord) =
        volume.withDensity (fun x => ENNReal.ofReal
          (B.kernelLimit σ (regularNativeGaussianNormalization φ p t x)))) ∧
      Tendsto ν (𝓝[>] (0 : ℝ))
        (𝓝 (⟨Measure.dirac (0 : φ.Coord),Measure.dirac.isProbabilityMeasure⟩ :
          ProbabilityMeasure φ.Coord)) := by
  obtain ⟨ν,hdensity,htrace⟩ :=
    B.exists_probability_rows_and_dirac_trace hI hIl hH hai hc hd hct htd hr hlim
  simpa only [regularNativeGaussianNormalization] using
    constant_metric_exists_normalized_probability_rows
      (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p)
      (regularNativeGramMatrix_posDef φ p t) B.kernelLimit ν hdensity htrace

end RicciFlow.VolumeDichotomy.Closing

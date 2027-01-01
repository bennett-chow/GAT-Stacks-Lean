/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.HilbertEmbeddingConvergence
import RicciFlow.Analysis.Sobolev.RiemannianCheegerEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactScalarH1Injective

/-!
# Strong convergence in the actual Riemannian H1 completion

Scalar L2 convergence and convergence of the exact Cheeger energies force strong
H1 convergence and strong convergence of the completed covariant derivatives.
The actual scalar injection and the exact half-gradient-energy identity supply
the result, without properness, completeness of the manifold or finite volume.
These are fixed-manifold conclusions, not convergence across varying spaces.
-/

noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

open Metric Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Geometry.Riemannian Integral.Measure
open Analysis.Parabolic.TensorSpectral Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Strong scalar convergence and exact Cheeger-energy convergence imply
convergence in the actual canonical Riemannian H1 completion. -/
theorem tendsto_tensorH1_of_scalar_energy_convergence
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {v : ℕ → TensorH1Compl g 0 0} {u : TensorH1Compl g 0 0}
    (hv : Tendsto (fun n => tensorH1ScalarLpNoncompact g (v n))
      atTop (𝓝 (tensorH1ScalarLpNoncompact g u)))
    (hE : Tendsto (fun n => cheegerEnergy (riemannianVolumeMeasure I M g)
      (tensorH1ScalarLpNoncompact g (v n))) atTop
      (𝓝 (cheegerEnergy (riemannianVolumeMeasure I M g)
        (tensorH1ScalarLpNoncompact g u)))) :
    Tendsto v atTop (𝓝 u) := by
  have hfinite : cheegerEnergy (riemannianVolumeMeasure I M g)
      (tensorH1ScalarLpNoncompact g u) ≠ (∞ : ℝ≥0∞) := by
    rw [cheegerEnergy_tensorH1ScalarLp_eq g hmetric]
    finiteness
  have hn : Tendsto (fun n => ‖tensorCovGradL2Compl g 0 0 (v n)‖ ^ 2)
      atTop (𝓝 (‖tensorCovGradL2Compl g 0 0 u‖ ^ 2)) := by
    have h := ((ENNReal.tendsto_toReal hfinite).comp hE).const_mul 2
    simpa only [Function.comp_def, cheegerEnergy_tensorH1ScalarLp_eq g hmetric,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (sq_nonneg _), ← mul_assoc,
      mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul] using h
  apply (tensorH1ScalarLpNoncompact g).tendsto_of_injective_of_norm_sq
    (tensorH1ScalarLpNoncompact_injective g) hv
  simpa only [tensorH1_scalar_derivative_norm_sq g] using (hv.norm.pow 2).add hn

/-- The actual completed covariant derivatives converge strongly, rather than
only their scalar magnitudes. -/
theorem tendsto_covGrad_of_scalar_energy_convergence
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {v : ℕ → TensorH1Compl g 0 0} {u : TensorH1Compl g 0 0}
    (hv : Tendsto (fun n => tensorH1ScalarLpNoncompact g (v n))
      atTop (𝓝 (tensorH1ScalarLpNoncompact g u)))
    (hE : Tendsto (fun n => cheegerEnergy (riemannianVolumeMeasure I M g)
      (tensorH1ScalarLpNoncompact g (v n))) atTop
      (𝓝 (cheegerEnergy (riemannianVolumeMeasure I M g)
        (tensorH1ScalarLpNoncompact g u)))) :
    Tendsto (fun n => tensorCovGradL2Compl g 0 0 (v n)) atTop
      (𝓝 (tensorCovGradL2Compl g 0 0 u)) :=
  (tensorCovGradL2Compl g 0 0).continuous.continuousAt.tendsto.comp
    (tendsto_tensorH1_of_scalar_energy_convergence g hmetric hv hE)
end RicciFlow.Analysis.Sobolev

/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.LocalH1GradientDifference
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10WeakSupport

/-! Canonical H1 zero error equals the actual local gradient-difference energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Geometry.Operator
open Analysis.Sobolev.IntrinsicLp
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For compact Lipschitz data agreeing locally with the original datum, the
H1_0 error of a locally C1 representative has exactly its actual original
squared gradient-difference integral on that domain, including its boundary. -/
theorem tensorH1_scalarH10_actual_gradient_difference_energy
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {F f b : M → ℝ} {L : ℝ≥0}
    (hF : ∀ x y, edist (F x) (F y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hFc : HasCompactSupport F) (hFf : ∀ x ∈ U, F =ᶠ[𝓝 x] f)
    (hb : ContMDiffOn I 𝓘(ℝ, ℝ) 1 b U)
    (u₀ u : TensorH1Compl g 0 0)
    (hrep₀ : (tensorH1ScalarLpNoncompact g u₀ : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] F)
    (hrep : (tensorH1ScalarLpNoncompact g u : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] b)
    (htrace : u - u₀ ∈ scalarH10 g U) :
    IntegrableOn (fun x => g.inner x (gradFun g b x - gradFun g f x)
      (gradFun g b x - gradFun g f x)) U (riemannianVolumeMeasure I M g) ∧
      (∫ x in U, g.inner x (gradFun g b x - gradFun g f x)
        (gradFun g b x - gradFun g f x) ∂riemannianVolumeMeasure I M g) =
        ‖tensorCovGradL2Compl g 0 0 (u - u₀)‖ ^ 2 := by
  obtain ⟨G, hG, hGn, _, hE⟩ :=
    scalarH10_exists_weak_gradient_zero_off g hU.measurableSet (u - u₀) htrace
  have hid := tensorH1_weak_error_gradient_eq_actual_difference g hU hF hFc
    hFf hb u₀ u hrep₀ hrep hG hGn
  have hGI : Integrable (fun x => g.inner x (G x) (G x))
      (riemannianVolumeMeasure I M g) := by
    have hs (x : M) : (Real.sqrt (g.inner x (G x) (G x))) ^ 2 =
        g.inner x (G x) (G x) := Real.sq_sqrt (metric_inner_self_nonneg g x (G x))
    simpa only [hs] using hGn.integrable_sq
  have heq : (fun x => g.inner x (G x) (G x))
      =ᵐ[(riemannianVolumeMeasure I M g).restrict U]
        (fun x => g.inner x (gradFun g b x - gradFun g f x)
          (gradFun g b x - gradFun g f x)) := by
    filter_upwards [hid] with x hx
    rw [hx]
  exact ⟨hGI.integrableOn.congr heq, (integral_congr_ae heq).symm.trans hE.symm⟩
end DifferentialGeometry

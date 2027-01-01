/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.TensorH1WeakEnergy
import CheegerColdingNaber.Geometry.Measure.BallProbabilityIntegrable

/-! Local normalized energy bounded by the canonical global H1 derivative. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every canonical global scalar H1 element has an actual finite-energy weak
gradient. Its normalized ball energy is bounded by the global canonical
derivative norm divided by the ball volume. Exterior energy is permitted, so
this conclusion is an inequality and requires no zero-boundary hypothesis. -/
theorem tensorH1_exists_normalized_ball_weak_energy_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) (u : TensorH1Compl g 0 0) :
    ∃ G : ∀ x : M, TangentSpace I x,
      HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g u) G ∧
      MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
        (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x : riemannianClosedBallOf g o R => g.inner x (G x) (G x))
        (riemannianBallProbability g hg o R hR : Measure _) ∧
      (∫ x : riemannianClosedBallOf g o R, g.inner x (G x) (G x)
        ∂(riemannianBallProbability g hg o R hR : Measure _)) ≤
        ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) := by
  obtain ⟨G, hG, hGmem, henergy⟩ := tensorH1_exists_weak_gradient_energy_noncompact g u
  have hsq (x : M) : (Real.sqrt (g.inner x (G x) (G x))) ^ 2 =
      g.inner x (G x) (G x) := Real.sq_sqrt (metric_inner_self_nonneg g x (G x))
  have hGI : Integrable (fun x => g.inner x (G x) (G x))
      (riemannianVolumeMeasure I M g) := by
    simpa only [hsq] using hGmem.integrable_sq
  refine ⟨G, hG, hGmem, integrable_ballProbability_of_integrable g hg o hR hGI, ?_⟩
  have hle : (∫ x in riemannianBallOf g o R, g.inner x (G x) (G x)
      ∂riemannianVolumeMeasure I M g) ≤ ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 := by
    rw [henergy]
    exact setIntegral_le_integral hGI
      (Eventually.of_forall fun x => metric_inner_self_nonneg g x (G x))
  have hratio := div_le_div_of_nonneg_right hle
    (show 0 ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) from
      measureReal_nonneg)
  rw [integral_riemannianBallProbability g hg o R hR (fun x => g.inner x (G x) (G x))]
  simpa only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, measureReal_def, div_eq_mul_inv, mul_comm] using hratio
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

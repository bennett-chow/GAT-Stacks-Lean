/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.ScalarH10WeakSupport
import CheegerColdingNaber.Geometry.Measure.BallProbabilityLp
import CheegerColdingNaber.Analysis.Sobolev.ScalarH10WeakGradient
import CheegerColdingNaber.Analysis.Sobolev.WeakGradientUniqueness
import CheegerColdingNaber.Analysis.Sobolev.TensorH1WeakEnergy
import CheegerColdingNaber.MeasureTheory.LpVariance
import CheegerColdingNaber.Analysis.Sobolev.NoncompactTensorH1Norm

/-! Actual normalized ball energy for canonical H1 zero elements. -/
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

/-- The canonical H1 zero energy on an actual ball equals its weak-gradient
energy for the canonical ball probability, with the precise volume factor.
Scalar and gradient representatives are genuinely L2 for that probability. -/
theorem scalarH10_exists_normalized_ball_weak_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) (u : TensorH1Compl g 0 0)
    (hu : u ∈ scalarH10 g (riemannianBallOf g o R)) :
    ∃ G : ∀ x : M, TangentSpace I x,
      HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g u) G ∧
      MemLp (fun x : riemannianClosedBallOf g o R => tensorH1ScalarLpNoncompact g u x) 2
        (riemannianBallProbability g hg o R hR : Measure _) ∧
      MemLp (fun x : riemannianClosedBallOf g o R => Real.sqrt (g.inner x (G x) (G x))) 2
        (riemannianBallProbability g hg o R hR : Measure _) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ riemannianBallOf g o R →
        tensorH1ScalarLpNoncompact g u x = 0 ∧ G x = 0) ∧
      (∫ x : riemannianClosedBallOf g o R, g.inner x (G x) (G x)
        ∂(riemannianBallProbability g hg o R hR : Measure _)) =
        ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) := by
  have hΩ : MeasurableSet (riemannianBallOf g o R) :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  obtain ⟨G, hG, hGmem, hzero, henergy⟩ := scalarH10_exists_weak_gradient_zero_off g hΩ u hu
  refine ⟨G, hG, memLp_ballProbability_of_memLp g hg o hR
    (Lp.memLp (tensorH1ScalarLpNoncompact g u)),
    memLp_ballProbability_of_memLp g hg o hR hGmem, hzero, ?_⟩
  rw [integral_riemannianBallProbability g hg o R hR (fun x => g.inner x (G x) (G x)),
    henergy]
  simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, measureReal_def, div_eq_mul_inv, mul_comm]
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
